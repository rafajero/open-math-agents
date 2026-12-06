import NearbyCover
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

namespace A240712.Round15
set_option maxRecDepth 50000
set_option maxHeartbeats 0
-- Verbatim membership predicate from OMA.S_oeis_a240712, under a local namespace.
def IsA240710 (p : ℕ) : Prop :=
  p.Prime ∧ ((p + 6).Prime ∨ (p + 12).Prime ∨ (p - 6).Prime ∨ (p - 12).Prime)
def Goal (n : ℕ) := ∃ p q : ℕ, IsA240710 p ∧ IsA240710 q ∧ p ≤ q ∧ p+q=2*n
def E6 (n : ℕ) := 300<n ∧ ¬Covered Nat.Prime 6 (2*n)
def Repair (n : ℕ) := Covered Nat.Prime 12 (2*n) ∨ NearDiagonal Nat.Prime 6 (2*n) ∨
  NearDiagonal Nat.Prime 12 (2*n) ∨ Mixed Nat.Prime (2*n)

private theorem endpoints (p : ℕ) :
    IsA240710 p ↔ Endpoint Nat.Prime 6 p ∨ Endpoint Nat.Prime 12 p := by
  unfold IsA240710 Endpoint; tauto
private theorem as_sum (n : ℕ) :
    Goal n ↔ PairSum (fun p => Endpoint Nat.Prime 6 p ∨ Endpoint Nat.Prime 12 p) (2*n) := by
  constructor
  · rintro ⟨p,q,hp,hq,_,hs⟩; exact ⟨p,q,(endpoints p).mp hp,(endpoints q).mp hq,hs⟩
  · rintro ⟨p,q,hp,hq,hs⟩
    by_cases ho : p≤q
    · exact ⟨p,q,(endpoints p).mpr hp,(endpoints q).mpr hq,ho,hs⟩
    · exact ⟨q,p,(endpoints q).mpr hq,(endpoints p).mpr hp,by omega,by omega⟩

theorem centers (n : ℕ) (hn : 300<n) :
    Covered Nat.Prime 6 (2*n) ↔ Nearby Nat.Prime 6 (2*(n-3)) ∨
      Nearby Nat.Prime 6 (2*n) ∨ Nearby Nat.Prime 6 (2*(n+3)) := by
  constructor
  · rintro ⟨T,h,hT|hT|hT⟩
    · exact Or.inr (Or.inr (by convert h using 1; omega))
    · exact Or.inr (Or.inl (hT.symm ▸ h))
    · exact Or.inl (by convert h using 1; omega)
  · rintro (h|h|h)
    · exact ⟨_,h,Or.inr (Or.inr (by omega))⟩
    · exact ⟨_,h,Or.inr (Or.inl rfl)⟩
    · exact ⟨_,h,Or.inl (by omega)⟩

theorem target_iff (n : ℕ) : Goal n ↔ Covered Nat.Prime 6 (2*n) ∨ Repair n := by
  rw [as_sum,full_cover _ Nat.not_prime_zero]
  unfold Repair; tauto
theorem tail_iff :
    (∀ n : ℕ, 300<n → (4<n → Goal n)) ↔ ∀ n, E6 n → Repair n := by
  constructor
  · intro h n ⟨hn,hm⟩
    exact ((target_iff n).mp (h n hn (by omega))).resolve_left hm
  · intro h n hn _
    apply (target_iff n).mpr
    by_cases hc : Covered Nat.Prime 6 (2*n)
    · exact Or.inl hc
    · exact Or.inr (h n ⟨hn,hc⟩)

-- r is half the distance between the two smaller endpoints.
def Row (n g r s : ℕ) : Prop :=
  let x := n-r-s
  x.Prime ∧ (x+2*g).Prime ∧ (x+2*r).Prime ∧ (x+2*r+2*g).Prime
theorem diagonal_iff (n g : ℕ) (hn : 300<n) (hg : g=3 ∨ g=6) :
    NearDiagonal Nat.Prime (2*g) (2*n) ↔
      ∃ r<g, ∃ s, (s=0 ∨ s=g ∨ s=2*g) ∧ Row n g r s := by
  constructor
  · rintro ⟨x,y,hx,hy,ho,hl,ht⟩
    let r := (y-x)/2
    have he : y=x+2*r := by dsimp [r]; rcases ht with h|h|h <;> omega
    have hr : r<g := by omega
    have row (s : ℕ) (hs : x=n-r-s) : Row n g r s := by
      dsimp only [Row]; rw [←hs,←he]; exact ⟨hx.1,hx.2,hy.1,hy.2⟩
    rcases ht with h|h|h
    · exact ⟨r,hr,0,Or.inl rfl,row 0 (by omega)⟩
    · exact ⟨r,hr,g,Or.inr (Or.inl rfl),row g (by omega)⟩
    · exact ⟨r,hr,2*g,Or.inr (Or.inr rfl),row _ (by omega)⟩
  · rintro ⟨r,hr,s,hs,h⟩
    obtain ⟨a,b,c,d⟩ := h
    refine ⟨n-r-s,n-r-s+2*r,⟨a,b⟩,⟨c,d⟩,by omega,by omega,?_⟩
    rcases hs with h|h|h <;> rcases hg with hg|hg <;> omega

def y (k : ℕ) := 196035299 + 465585120*k
def index (k : ℕ) := 98017920 + 232792560*k
theorem divisible_family (k : ℕ) : 12252240 ∣ index k :=
  ⟨8+19*k,by unfold index; omega⟩
private theorem composite_of_factor {a p : ℕ} (h : a ∣ p) (lo : 1<a) (hi : a<p) : ¬p.Prime := by
  intro hp; have := hp.eq_one_or_self_of_dvd a h; omega

theorem missing_neighbors (k : ℕ) :
    ¬(y k-6).Prime ∧ ¬(y k+6).Prime ∧ ¬(y k-12).Prime := by
  unfold y
  exact ⟨composite_of_factor (a:=19) (by omega) (by decide) (by omega),
         composite_of_factor (a:=5) (by omega) (by decide) (by omega),
         composite_of_factor (a:=7) (by omega) (by decide) (by omega)⟩

theorem anchor_iff (k : ℕ) (hy : (y k).Prime) :
    IsA240710 541 ∧ IsA240710 (y k) ∧ 541 ≤ y k ∧ 541+y k=2*index k ↔
    (y k+12).Prime := by
  obtain ⟨a,b,c⟩ := missing_neighbors k
  have hx : IsA240710 541 := ⟨by decide,Or.inl (by decide)⟩
  constructor
  · rintro ⟨_,⟨_,h|h|h|h⟩,_,_⟩ <;> tauto
  · intro h
    exact ⟨hx,⟨hy,Or.inr (Or.inl h)⟩,by unfold y; omega,by unfold y index; omega⟩

theorem mixed_repair (k : ℕ) (hy : (y k).Prime) (hp : (y k+12).Prime) :
    Mixed Nat.Prime (2*index k) := by
  exact ⟨541,y k,⟨by decide,by decide⟩,⟨hy,hp⟩,Or.inl (by unfold index y; omega)⟩

theorem explicit_mixed : Mixed Nat.Prime (2*796395600) := by
  apply mixed_repair 3
  · norm_num [y]
  · norm_num [y]

#print axioms explicit_mixed
#print axioms centers
#print axioms tail_iff
#print axioms diagonal_iff
#print axioms divisible_family
#print axioms missing_neighbors
#print axioms anchor_iff
#print axioms mixed_repair
end A240712.Round15
