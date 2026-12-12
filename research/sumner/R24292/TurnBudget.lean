import FanReservoir
open Finset
namespace SumnerLowDegree.TurnBudget

/-- S includes lengths of all terminal paths. At most m of them have
length below three. K is the mass reserved in O for nonterminal blocks. -/
theorem capacity {S m arms s K g : ℕ}
    (lengths : 2*arms ≤ S+m) (size : arms ≤ S)
    (blocks : 5*g ≤ K) (half : 2*(K+s) ≤ K+g+S+m+1) :
    s-m ≤ S-arms := by omega

/-- Earlier allocated full chunks have at least two vertices, except
for at most m chunks of size one. All m unused positions stay eligible. -/
theorem chunk_entry {j p m wins : ℕ}
    (mass : 2*j ≤ p+m) (supply : p+m+2 ≤ 2*wins) :
    j < wins := by omega

theorem gate_count {s m q : ℕ} (nonempty : 0 < q) (take : m+1 < s)
    (chunks : 2*(q-1)+1 ≤ s-m-1 + m) : 2*q ≤ s := by omega

/-- Even a block of five vertices suffices to protect every last
available choice. Use the better of two bounds on threatened vertices. -/
theorem safe_five {s j danger d : ℕ}
    (_res : 2 ≤ s) (few : danger ≤ 2*j+1) (small : danger ≤ s)
    (degree : s+5*j+2 ≤ 2*d) : j+danger < d := by omega

/-- Each local component can use either of two independent bounds.
B is the number of branching vertices, F the long terminal arms,
m the short terminal arms. -/
theorem component {B F m E : ℕ} (pos : 1 ≤ B)
    (ordinary : E+1 ≤ F+m)
    (recursive : E+1 ≤ B+m) :
    2*E+1 ≤ (B-1+F+m)+m := by omega

/-- Sum the segment and turn charges over components. -/
theorem combine {V : Type} (C : Finset V) (e links turns : V → ℕ)
    {H U a : ℕ} (localCost : ∀ x ∈ C, 2*e x ≤ links x + turns x)
    (edges : (∑ x ∈ C, links x)+1 ≤ H)
    (distinct : ∑ x ∈ C, turns x ≤ U)
    (active : H+U ≤ a) :
    2*(∑ x ∈ C, e x)+1 ≤ a := by
  have h := sum_le_sum localCost
  rw [sum_add_distrib, ← mul_sum] at h
  omega

theorem final_budget {n a E : ℕ} (size : a ≤ n)
    (fit : 2*E+1 ≤ a) : (n+E)+(n+E-a)-1 ≤ 2*n-2 := by omega

#print axioms capacity
#print axioms chunk_entry
#print axioms gate_count
#print axioms safe_five
#print axioms component
#print axioms combine
#print axioms final_budget
end SumnerLowDegree.TurnBudget

namespace SumnerLowDegree.TurnBudget
/-- Stronger version when gates for distance ≥3 are free.
For blocks of mass ≥5 cap threatened choices by the residual too. -/
theorem protect_short {s j danger d : ℕ} (threat : danger ≤ 2*j+1)
    (limited : danger ≤ s) (degree : s+5*j+3 ≤ 2*d) :
    j+danger < d := by omega

theorem short_chunks {s m q : ℕ} (pos : 1 ≤ q) (used : m < s)
    (mass : 2*(q-1)+1 ≤ s-m + m) : 2*q ≤ s+1 := by omega

theorem gate_available {s j q d : ℕ} (count : 2*q ≤ s+1)
    (degree : s+5*j+3 ≤ 2*d) : q+j < d := by omega

theorem turns_only {H U a m : ℕ} (edges : m < H) (turns : m ≤ U)
    (active : H+U ≤ a) : 2*m+1 ≤ a := by omega

/-- After deleting some vertices, if a maximum-indegree vertex
loses at most one entry, every strict new leader lost none. -/
theorem new_leader {oldA oldY newA newY goneY : ℕ}
    (before : oldY ≤ oldA) (loss : oldA ≤ newA+1)
    (split : oldY = newY+goneY) (better : newA < newY) :
    goneY = 0 ∧ oldA = oldY := by omega

#print axioms protect_short
#print axioms short_chunks
#print axioms gate_available
#print axioms turns_only
#print axioms new_leader
end SumnerLowDegree.TurnBudget
