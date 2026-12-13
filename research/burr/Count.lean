import BurrCut
/- BURR-P02.1. Written argument; only the arithmetic step below is formal.
The universal link condition of bridgeCut cannot be guaranteed on a
prescribed tree edge with both component sizes a,b >= 5. This says nothing
against containment. Use a tournament on N = 2(a+b)-2 vertices obtained by
deleting one vertex from the cyclic regular tournament of order N+1.
Its underlying clique is vertex-critical and both minimum degrees are at
least N/2-1. Consider any disjoint sides A,B of sizes at least 2a-2+p,
2b-2+q respectively. Write s <= t for their sorted sizes and u=N-s-t.
Thus s >= 8 and p+q+u <= 2. Count backward arcs B -> A. Sum outdegrees
in B if it is the larger side, indegrees in A otherwise. Subtract the
t(t-1)/2 internal arcs and at most tu arcs involving unused vertices.
There remain at least t(s-1-u)/2 > 2t backward arcs. If either slack is
zero, a backward star with three leaves in the required direction already
violates link (average on either side exceeds two). Otherwise p=q=1 and
u=0. For each vertex i on the larger side let d i count its backward
neighbours on the smaller side. By cutCount some ordered pair of distinct
smaller vertices occurs at least twice among these neighbourhoods.
The resulting backward 2 by 2 rectangle violates link, since chromatic
numbers of subsets are their sizes. This is the standard double counting
argument for excluding K₂,₂, applied here to the sufficient condition only.
Next: test arcs between actual feasible root sets, not all large subsets. -/
open Finset
namespace BurrP1
theorem cutCount {s t : ℕ} (hs : 8 ≤ s) (hst : s ≤ t) (d : Fin t → ℕ)
    (density : t*(s-1) ≤ 2*∑ i, d i) :
    s*(s-1) < ∑ i, d i * (d i - 1) := by
  have line (x : ℕ) : 6*x ≤ x*(x-1)+12 := by
    by_cases h : x ≤ 2
    · omega
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ x by omega)
    rw [show 3+y-1=2+y by omega, Nat.add_mul, Nat.mul_add y]
    have hy := Nat.le_mul_self y
    omega
  have h := sum_le_sum (s := univ) (fun i _ => line (d i))
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have u := Nat.mul_le_mul_right (s-1) hst
  have v := Nat.mul_lt_mul_of_pos_left (show 6 < s-1 by omega) (show 0 < t by omega)
  omega
end BurrP1
#print axioms BurrP1.cutCount
