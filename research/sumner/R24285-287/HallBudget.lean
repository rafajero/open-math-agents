import OutsideRoom

open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.GreedyAbsorption
open Degrees AbsorbingPairs

-- Draft. This bounds candidate images only, not capacity of the external leaves.
theorem branch_pool_parametric {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n k m t : ℕ} (hk : 4 ≤ k) (ht : 1 ≤ t) (hm : m = 3*t+1)
    (order : n = 7*(k*m)+6) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (leaves : 5*(k*m)+5 ≤ #{s | #{z | D.Adj z s} = 1 ∧ ∀ z, ¬ D.Adj s z})
    (exc : NoSinkAbsorption G D n) (U : Finset V) (size : U.card = n-1) :
    2*(k*m)+1 ≤ #{x ∈ U | 7*m+11 < #(out G.Adj univ x) ∧
      k*m/2+3 < #(out G.Adj Uᶜ x)} := by
  have hm4 : 4 ≤ m := by omega
  have hkm : 4*m ≤ k*m := Nat.mul_le_mul_right m hk
  have h := many_with_outside_room (j := 5*(k*m)+5) (g := 7*m+11)
    (e := k*m/2+3) host tour (by omega) (by omega) leaves exc U (by omega) (by omega)
  omega

-- A terminal parent has at least one incoming edge in the core.
theorem reduced_forest_room_total {n s j w q : ℕ}
    (hLarge : s+j+5 ≤ n+w) (hDense : 2*n ≤ s+2*j+8)
    (hq : 0 < q) :
    2*(n-w-q)-2 ≤ n+j-1-w := by
  omega

theorem reduced_forest_room_remove_lightest {n s j w L a : ℕ}
    (hjs : j ≤ s) (hDense : 2*n ≤ s+2*j+8) (hw : w ≤ j)
    (hTotal : s+4 ≤ L) (ha : 4*a ≤ L) :
    2*(n-(L-a))-2 ≤ n+j-1-w := by
  have hRemains : n ≤ 2*(L-a) := by omega
  omega

-- L is total size of the selected blocks, E is total excess.
theorem private_arm_room {n s j w L E : ℕ}
    (hLarge : s+j+4 ≤ n+w) (hDense : 3*n+E ≤ 2*s+3*j+9)
    (hMass : 3*w ≤ 2*L+E) :
    2*(n-L)-2 ≤ n+j-1-w := by
  omega

theorem minimal_prefix_cap {n j w L a s M : ℕ}
    (hw : w ≤ j) (hNeed : n+j-1-w < 2*(n-(L-a))-2)
    (ha : a ≤ M) (hCap : n/2+M ≤ s+4) : L ≤ s+3 := by
  omega

theorem mixed_family_bounds {h b : ℕ} (hh : 5 ≤ h) (hb : b ≤ h) :
    3*(7*h+3*b-1)+3*(h-b) ≤ 5*(5*h+b)+9 ∧
    (7*h+3*b-1)/2 + 9 ≤ 5*h+b+4 := by
  omega

#print axioms branch_pool_parametric
#print axioms reduced_forest_room_total
#print axioms reduced_forest_room_remove_lightest
#print axioms private_arm_room
#print axioms minimal_prefix_cap
#print axioms mixed_family_bounds
end SumnerLowDegree.GreedyAbsorption
