import Lean
namespace Sumner1620
/-- Adding vertices to non-singleton components adds two exterior sites and
two required slots per vertex. The number of positive sites needed is fixed. -/
theorem lift_deficit (N W t h : Nat) : t - ((N+2*h)-(W+2*h)) = t-(N-W) := by omega
theorem minimum_size (m q s t : Nat) (large : 3 ≤ m) (space : t ≤ 2*m+5)
    (parts : 2*q-s ≤ m) : max 3 (max ((t-4)/2) (2*q-s)) ≤ m := by omega
theorem core_space (t : Nat) : t ≤ 2*((t-4)/2)+5 := by omega
theorem minimum_budget (q s t : Nat) (needed : 5+2*q-s<t) (h : s≤q) :
    q<t-5 ∧ 2*q-s≤t-6 := by omega
theorem two_heaviest (h second rest L : Nat) (sum : h+rest=25)
    (large : 14≤h) (pigeon : rest≤6*second) (slack : 9≤L) :
    rest-second≤L := by omega
#print axioms lift_deficit
#print axioms minimum_size
#print axioms core_space
#print axioms minimum_budget
#print axioms two_heaviest
end Sumner1620
