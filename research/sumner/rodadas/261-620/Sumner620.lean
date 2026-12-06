import Lean
namespace Sumner620

/-- At eleven positive rows, fewer than five cheap rows forces four unit costs. -/
theorem cheap_fallback (a b c d : Nat) (num : a+b+c+d=11)
    (cost : a+2*b+3*c+4*d=25) (few : a+b<5) :
    a=4 ∧ b=0 ∧ c=7 ∧ d=0 := by omega

/-- Two components, one singleton. The larger component takes three sites
unless it has order two, which forces the entire tree to have order ten. -/
theorem two_components (n m : Nat) (size : n=7+1+m) (hm : 2≤m) :
    n=10 ∨ 3≤2*m-2 := by omega

/-- With three components, the number of positive sites required is exactly
the number of singleton components. -/
theorem three_components (s : Nat) (bound : s≤3) :
    11-(5+2*3-s)=s := by omega

theorem smallest_two (a b c : Nat) (ab : a≤b) (bc : b≤c)
    (edges : a+b+c≤5) : a+b≤3 := by omega
#print axioms cheap_fallback
#print axioms two_components
#print axioms three_components
#print axioms smallest_two
end Sumner620
