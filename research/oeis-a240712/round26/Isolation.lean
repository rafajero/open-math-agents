import Residual
namespace A240712.Round26
open Round25

theorem same_six {P : Nat → Prop} (h0 : ¬P 0) {p q n : Nat}
    (hp : Pure P 6 12 p) (hq : P q) (hs : p+q=2*n)
    (neighbor : P (q+6) ∨ P (q-6)) :
    Covered P 6 (2*n) ∨ NearDiagonal P 6 (2*n) :=
  (exact_cover P h0 6 _).mp ⟨p,q,hp.1,⟨hq,neighbor⟩,hs⟩

theorem isolated {P : Nat → Prop} (h0 : ¬P 0) {p q n : Nat}
    (hr : Residual P n) (hm : ¬Mixed P (2*n))
    (hp : Pure P 6 12 p) (hq : P q) (hs : p+q=2*n) :
    ¬P (q-12) ∧ ¬P (q-6) ∧ ¬P (q+6) ∧ ¬P (q+12) := by
  have h₆ (h : P (q+6) ∨ P (q-6)) : False :=
    (same_six h0 hp hq hs h).elim hr.2.1 hr.2.2.2.1
  have h₁₂ (h : P (q+12) ∨ P (q-12)) : False :=
    hm ((mixed_iff P h0 _).mp ⟨p,q,hp.1,⟨hq,h⟩,hs⟩)
  exact ⟨fun h => h₁₂ (.inr h), fun h => h₆ (.inr h),
    fun h => h₆ (.inl h), fun h => h₁₂ (.inl h)⟩

-- A concrete progression. Filtering the three other neighbours through 17 and
-- primality of its central term are separate assertions in the accompanying proof.
def period := 660*23*29*83*7*13*17
def qterm (k : Nat) := 8039 + period*k
def index (k : Nat) := 4290 + (period/2)*k

theorem progression (k : Nat) :
    330 ∣ index k ∧ 541+qterm k=2*index k ∧
    23 ∣ qterm k-12 ∧ 29 ∣ qterm k-6 ∧ 5 ∣ qterm k+6 ∧ 83 ∣ qterm k+12 := by
  unfold index qterm period
  omega

theorem initial_coprime : Nat.gcd 8039 period=1 := by decide
theorem rough_three (k : Nat) :
    Nat.gcd (qterm k-12) 510510=1 ∧ Nat.gcd (qterm k-6) 510510=1 ∧
    Nat.gcd (qterm k+12) 510510=1 := by
  have modg (x a : Nat) (h : x%510510=a%510510) :
      Nat.gcd x 510510=Nat.gcd a 510510 := by
    rw [Nat.gcd_comm x, Nat.gcd_comm a, Nat.gcd_rec 510510 x, Nat.gcd_rec 510510 a,h]
  have h₁ := modg (qterm k-12) 8027 (by unfold qterm period; omega)
  have h₂ := modg (qterm k-6) 8033 (by unfold qterm period; omega)
  have h₃ := modg (qterm k+12) 8051 (by unfold qterm period; omega)
  exact ⟨h₁.trans (by decide), h₂.trans (by decide), h₃.trans (by decide)⟩

#print axioms same_six
#print axioms isolated
#print axioms progression
#print axioms initial_coprime
#print axioms rough_three
end A240712.Round26
