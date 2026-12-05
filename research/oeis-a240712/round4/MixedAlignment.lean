import DivisibleTargets

namespace A240712

/-- A summand of a Goldbach partition (either position is allowed). -/
def Part (P : ℕ → Prop) (T a : ℕ) : Prop := P a ∧ ∃ b, P b ∧ a+b=T

def Aligned (P : ℕ → Prop) (U : ℕ) : Prop :=
  ∃ x, Part P U (x+6) ∧ Part P (U+6) x

def BaseMixed (P : ℕ → Prop) (s : ℕ) : Prop :=
  ∃ x y, Lower P 6 x ∧ Lower P 12 y ∧ x+y=s

theorem base_iff_aligned (P : ℕ → Prop) (s : ℕ) :
    BaseMixed P s ↔ Aligned P (s+6) := by
  constructor
  · rintro ⟨x,y,⟨hx,h6⟩,⟨hy,h12⟩,hs⟩
    exact ⟨x,⟨h6,y,hy,by omega⟩,hx,y+12,h12,by omega⟩
  · rintro ⟨x,⟨h6,y,hy,hs⟩,hx,b,hb,ht⟩
    have he : b=y+12 := by omega
    exact ⟨x,y,⟨hx,h6⟩,⟨hy,he ▸ hb⟩,by omega⟩

def AdjacentTest (P : ℕ → Prop) (t : ℕ) : Prop :=
  ∃ U, Aligned P U ∧ (t+6=U ∨ t=U ∨ t=U+6 ∨ t=U+12)

theorem mixed_iff_adjacent (P : ℕ → Prop) (t : ℕ) :
    Mixed P t ↔ AdjacentTest P t := by
  constructor
  · rintro ⟨x,y,hx,hy,ht⟩
    exact ⟨x+y+6,(base_iff_aligned P (x+y)).mp ⟨x,y,hx,hy,rfl⟩,by omega⟩
  · rintro ⟨U,ha,ht⟩
    have hU : 6≤U := by
      obtain ⟨x,⟨_,y,_,hs⟩,_⟩ := ha
      omega
    have he : U=U-6+6 := by omega
    obtain ⟨x,y,hx,hy,hs⟩ := (base_iff_aligned P (U-6)).mpr (he ▸ ha)
    exact ⟨x,y,hx,hy,by omega⟩

theorem divisible_residual {n R : ℕ} (hR : 18≤R) (hn : 2*R<n)
    (hdiv : DivisibleThrough n R)
    (h6 : ¬ Covered Nat.Prime 6 (2*n)) (h12 : ¬ Covered Nat.Prime 12 (2*n)) :
    PairSum (fun p => Endpoint Nat.Prime 6 p ∨ Endpoint Nat.Prime 12 p) (2*n)
      ↔ AdjacentTest Nat.Prime (2*n) := by
  rw [divisible_iff hR hn hdiv, ← mixed_iff_adjacent]
  simp only [h6,h12,false_or]

#print axioms base_iff_aligned
#print axioms mixed_iff_adjacent
#print axioms divisible_residual
end A240712
