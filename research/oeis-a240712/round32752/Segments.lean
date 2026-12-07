import Std
namespace A240712.Round32752
def capacity (n : Nat) := (n+1)/2

private theorem doubled (ns : List Nat) :
    2*(ns.map capacity).sum = ns.sum + (ns.map (fun n => n%2)).sum := by
  induction ns with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    unfold capacity at *
    omega

/-- If k deleted vertices leave runs of lengths ns, the capacity
saving is determined by k and the number of odd runs. -/
theorem segments (n k : Nat) (ns : List Nat) (h : n = k + ns.sum) :
    2*capacity n + (ns.map (fun v => v%2)).sum =
      2*(ns.map capacity).sum + k + n%2 := by
  rw [doubled]
  unfold capacity
  omega
theorem budget_obstruction (k c final queries : Nat) (drop : c ≤ final + queries)
    (insufficient : k + queries ≤ c) : k ≤ final := by omega
#print axioms budget_obstruction
#print axioms segments
end A240712.Round32752
