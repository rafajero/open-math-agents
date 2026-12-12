import FanReservoir
namespace SumnerLowDegree.RootShift

/-- The downward weight is arcs plus branching excess. -/
def weight (d : ℕ) := d + (d-1)

theorem local_shift (d : ℕ) : weight d + 1 ≤ weight (d+1) := by
  unfold weight
  omega

/-- Add the contributions of the vertices of the directed path. -/
theorem path_shift (l : List ℕ) :
    (l.map weight).sum + l.length ≤ (l.map (fun d => weight (d+1))).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have := local_shift a
    omega

/-- Numeric implication only. The tree decomposition and unavoidability
argument use Dross and Havet, Lemma 15, outside this module. -/
theorem shifted_budget {n k x y z d mixed : ℕ}
    (gain : x+d ≤ y) (split : y+z+mixed+2 ≤ n+k)
    (enough : 3*k ≤ n+d+mixed+1) :
    n+k-1 + min x z ≤ 2*n-2 := by omega

/-- Count the leaves of the auxiliary out-arborescence directly. -/
theorem equivalent_tree_budget {n extra active : ℕ}
    (size : active ≤ n+extra) (room : 2*extra+1 ≤ active) :
    (n+extra)+(n+extra-active)-1 ≤ 2*n-2 := by omega

#print axioms local_shift
#print axioms path_shift
#print axioms shifted_budget
#print axioms equivalent_tree_budget

/-- Long links supply distinct vertices with an outward child unless they
themselves exhibit a long directed path. Only the budget is checked here. -/
theorem subdivided_budget {n k centers tips long d extra active x y z : ℕ}
    (gain : x+d ≤ y) (split : y+z+2 ≤ n+k)
    (excess : extra+1 ≤ tips) (size : active ≤ n+extra)
    (mass : 2*tips ≤ centers+long+1)
    (dichotomy : 3*k ≤ n+d+1 ∨ centers+long ≤ active) :
    n+k-1+min x z ≤ 2*n-2 ∨
      (n+extra)+(n+extra-active)-1 ≤ 2*n-2 := by
  rcases dichotomy with a|a
  · exact Or.inl (shifted_budget (mixed := 0) gain (by omega) (by omega))
  · exact Or.inr (equivalent_tree_budget size (by omega))

/-- Changing the root to an incoming neighbour removes one down arc,
loses at most one down-active vertex and never loses an up-active one. -/
theorem reroot_preserves {D B A D' B' A' : ℕ}
    (good : 2*(D-B)+1 ≤ A) (step : D'+1 = D)
    (lost : B ≤ B'+1) (more : A ≤ A') : 2*(D'-B')+1 ≤ A' := by omega

#print axioms subdivided_budget
#print axioms reroot_preserves
end SumnerLowDegree.RootShift
