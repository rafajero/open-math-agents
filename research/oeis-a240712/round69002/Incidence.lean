import Std
namespace A240712.Round69002

/-- Degrees of the marked vertices in the residual path graph.
A zero degree contributes one isolated factor witness. -/
theorem incidence_bound (ds : List Nat) :
    ds.length ≤ ds.count 0 + ds.sum := by
  induction ds with
  | nil => decide
  | cons a tail ih =>
    cases a with
    | zero => simp at *; omega
    | succ a => simp at *; omega

theorem enough (ds : List Nat) (d : Nat)
    (h : d + ds.sum ≤ ds.length) : d ≤ ds.count 0 := by
  have := incidence_bound ds
  omega
#print axioms incidence_bound
#print axioms enough
end A240712.Round69002
