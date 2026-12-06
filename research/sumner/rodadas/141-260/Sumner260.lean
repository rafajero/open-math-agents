import Lean
namespace Sumner260
/-- Numerical core of the split for t=11 and at least four components. -/
theorem slots (q s : Nat) (hq : 4 ≤ q) (hs : s ≤ q) :
    (11-(5+2*q-s) ≤ 2) ∧
    (11-(5+2*q-s) = 2 → q=4 ∧ s=4) ∧
    (6 ≤ q → 11-(5+2*q-s) = 0) := by omega

/-- The two smallest linkage degrees use at most three boundary arcs. -/
theorem cheapest (a b c d : Nat) (h : a ≤ b) (i : b ≤ c) (j : c ≤ d)
    (budget : a+b+c+d ≤ 7) : a+b ≤ 3 := by omega

/-- There cannot be ten positive exterior rows costing at least three. -/
theorem cheap_rows (expensive : Nat) (budget : 3*expensive ≤ 25) :
    expensive ≤ 8 := by omega
#print axioms slots
#print axioms cheapest
#print axioms cheap_rows
end Sumner260
