import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
namespace A240712.Round9
/-- The old candidates E may be specified by any interval and any preceding sieve.
The second coordinate d is the branch offset 6*j. -/
theorem empty_iff_cover {q : ℕ} (t : ZMod q) (E : ZMod q → ZMod q → Prop) :
    (¬ ∃ x d, E x d ∧ x ≠ 0 ∧ x+6 ≠ 0 ∧ t-d-x ≠ 0 ∧ t-d-x+12 ≠ 0) ↔
    ∀ x d, E x d → x=0 ∨ x= -6 ∨ x+d=t ∨ x+d=t+12 := by
  have h₁ (x d : ZMod q) : t-d-x=t-(x+d) := by ring
  have h₂ (x d : ZMod q) : t-d-x+12=(t+12)-(x+d) := by ring
  classical
  constructor
  · intro h x d hx
    by_contra! hn
    apply h
    refine ⟨x,d,hx,hn.1,?_,?_,?_⟩
    · exact fun e => hn.2.1 (add_eq_zero_iff_eq_neg.mp e)
    · rw [h₁]
      exact fun e => hn.2.2.1 (sub_eq_zero.mp e).symm
    · rw [h₂]
      exact fun e => hn.2.2.2 (sub_eq_zero.mp e).symm
  · rintro h ⟨x,d,hx,h0,h6,ht,h12⟩
    rcases h x d hx with e|e|e|e
    · exact h0 e
    · exact h6 (add_eq_zero_iff_eq_neg.mpr e)
    · exact ht ((h₁ x d).trans (sub_eq_zero.mpr e.symm))
    · exact h12 ((h₂ x d).trans (sub_eq_zero.mpr e.symm))

def passes (n x j : ℕ) : Bool :=
  let y := 2*n-6*j-x
  [x,x+6,y,y+12].all (fun v => Nat.gcd v 510510 == 1)
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem rejected : ∀ i : Fin 497, ∀ j : Fin 4,
    passes 264983 (222144+i.val) j.val = false := by decide
theorem endpoints :
    ([0,1,2,3].any (passes 264983 222143) &&
     [0,1,2,3].any (passes 264983 222641)) = true := by decide
#print axioms empty_iff_cover
#print axioms rejected
#print axioms endpoints
end A240712.Round9
