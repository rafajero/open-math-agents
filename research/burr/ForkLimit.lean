import ForkBound
namespace BurrP1.Twin.Spine.Fork.Limit

/-- Moving the double witness requirement up one level fails for the
    same propagation rule. Only a local test of that proposed invariant. -/
def arc (x y : Fin 3) := x.val = y.val + 1
def old (x : Fin 3) := if x.val = 2 then 2 else 1
def raised (x : Fin 3) := x.val+1
def admissible (f : Fin 3 → ℕ) :=
  ∀ v, (1 < f v → ∃ w, arc v w ∧ f w+1=f v) ∧
    (f v=3 → ∃ w z, arc v w ∧ arc v z ∧ f w=2 ∧ f z=2 ∧ w ≠ z)

theorem fails :
    admissible old ∧ arc 1 0 ∧ old 1=old 0 ∧ arc 2 1 ∧ old 2=old 1+1 ∧
    raised 0=old 0 ∧ raised 1=old 1+1 ∧ raised 2=old 2+1 ∧ ¬admissible raised := by
  simp only [admissible,arc,old,raised]
  decide
#print axioms fails
end BurrP1.Twin.Spine.Fork.Limit
