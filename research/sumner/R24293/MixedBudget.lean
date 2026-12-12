import GreedyPool
namespace SumnerLowDegree.GreedyPool

/-- H centers have A direct links. The short arms paid by a change
of direction and the arms charged to direct links have separate budgets. -/
theorem orientations {H A back changes active E : ℕ}
    (turns : changes + A + 1 ≤ H)
    (orient : 2*back ≤ A)
    (parents : H+changes ≤ active)
    (cost : E ≤ changes + back) :
    2*E+1 ≤ active := by omega

/-- A subtree entirely inside the predecessor set costs B places.
The extra allowance r makes the capacity of the other arms sufficient. -/
theorem adjacent_capacity {B K g S f m eps r s : ℕ}
    (arms : f ≤ S)
    (balance : B + g + 2*f ≤ K+S+m+eps+1+r)
    (maximal : 2*(K+s) ≤ K+g+S+m+eps+r+B) :
    s-m-eps-r ≤ S-f := by omega

theorem allowance {B K g S f m eps : ℕ} :
    B + g + 2*f ≤ K+S+m+eps+1+
      (B+g+2*f-(K+S+m+eps+1)) := by omega

#print axioms orientations
#print axioms adjacent_capacity
#print axioms allowance
end SumnerLowDegree.GreedyPool
