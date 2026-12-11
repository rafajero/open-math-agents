import GreedyAbsorption
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.GreedyAbsorption
open Degrees AbsorbingPairs

/-- Many vertices simultaneously have large global and external scores. -/
theorem many_with_outside_room {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n j g e : ℕ} (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (positive : 0 < j) (room : j+2 ≤ n)
    (leaves : j ≤ #{s | #{z | D.Adj z s} = 1 ∧ ∀ z, ¬ D.Adj s z})
    (exc : NoSinkAbsorption G D n) (U : Finset V)
    (globalCap : 2*g ≤ j+2) (externalCap : 2*(U.card+e) ≤ 3*j+1) :
    U.card < j + #{x ∈ U | g < #(out G.Adj univ x) ∧ e < #(out G.Adj Uᶜ x)} := by
  classical
  by_contra! few
  let A := U.filter fun x => g < #(out G.Adj univ x) ∧ e < #(out G.Adj Uᶜ x)
  have enough : j ≤ (U \ A).card := by
    rw [card_sdiff_of_subset (show A ⊆ U from filter_subset _ _)]
    change j + A.card ≤ U.card at few
    omega
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq enough
  have lower := sum_global_outdegrees_gt_successor_mul host tour positive room leaves exc S size
  let B := S.filter fun x => g < #(out G.Adj univ x)
  let T := S \ B
  have bs : B ⊆ S := filter_subset _ _
  have bu : B ⊆ U := bs.trans (sub.trans sdiff_subset)
  have split : T.card + B.card = j := (card_sdiff_add_card_eq_card bs).trans size
  have small : (∑ x ∈ T, #(out G.Adj univ x)) ≤ T.card*g := by
    calc
      _ ≤ ∑ _x ∈ T, g := by
        apply sum_le_sum
        intro x hx
        exact le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
      _ = _ := by simp
  have bound (x : V) (hx : x ∈ B) :
      #(out G.Adj univ x) + #(inc G.Adj B x) + 1 ≤ U.card + e := by
    have ext : #(out G.Adj Uᶜ x) ≤ e := le_of_not_gt fun h =>
      (mem_sdiff.mp (sub (bs hx))).2 (mem_filter.mpr ⟨bu hx,(mem_filter.mp hx).2,h⟩)
    have eq : out G.Adj univ x = out G.Adj U x ∪ out G.Adj Uᶜ x := by
      simp only [out, ← filter_union, union_compl]
    have up := card_union_le (out G.Adj U x) (out G.Adj Uᶜ x)
    rw [← eq] at up
    have incLe : #(inc G.Adj B x) ≤ #(inc G.Adj U x) := card_le_card (filter_subset_filter _ bu)
    have := Degrees.split G.Adj tour (bu hx)
    omega
  have total := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at total
  have internal : (∑ x ∈ B, #(inc G.Adj B x)) + (∑ x ∈ B, #(inc G.Adj B x)) =
      B.card * (B.card-1) := by
    have flip : (∑ x ∈ B, #(inc G.Adj B x)) = ∑ x ∈ B, #(out G.Adj B x) := by
      simp only [out, inc, card_filter]
      exact sum_comm
    conv_lhs => lhs; rw [flip]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ B, (B.card-1) := by
        apply sum_congr rfl
        intro x hx
        have := Degrees.split G.Adj tour hx
        omega
      _ = _ := by simp
  have capB := Nat.mul_le_mul_left B.card externalCap
  rw [← Nat.mul_assoc, Nat.mul_comm B.card 2, Nat.mul_assoc,
    show 3*j+1 = 2*(j+1)+(j-1) by omega, Nat.mul_add B.card (2*(j+1)) (j-1), ← Nat.mul_assoc B.card 2 (j+1),
    Nat.mul_comm B.card 2, Nat.mul_assoc] at capB
  have capT := Nat.mul_le_mul_left T.card (show 2*g+B.card ≤ 2*(j+1) by omega)
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm T.card 2, Nat.mul_assoc,
      ← Nat.mul_assoc T.card 2, Nat.mul_comm T.card 2, Nat.mul_assoc 2 T.card (j+1)] at capT
  have loss := Nat.mul_le_mul_left B.card (show j-1 ≤ B.card-1+T.card by omega)
  rw [Nat.mul_add, Nat.mul_comm B.card T.card] at loss
  have decomp : (∑ x ∈ T, #(out G.Adj univ x)) + (∑ x ∈ B, #(out G.Adj univ x)) =
      ∑ x ∈ S, #(out G.Adj univ x) := sum_sdiff bs
  have eq : T.card*(j+1) + B.card*(j+1) = j*(j+1) := by rw [← Nat.add_mul,split]
  omega

#print axioms many_with_outside_room

/-- Simultaneously safe images for the 26-vertex skeleton of a 91-vertex branch. -/
theorem branch_pool {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] {G : Digraph V} [DecidableRel G.Adj] {D : Digraph W} [DecidableRel D.Adj]
    {n k : ℕ} (hk : 4 ≤ k) (order : n = 91*k+6)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (leaves : 65*k+5 ≤ #{s | #{z | D.Adj z s} = 1 ∧ ∀ z, ¬ D.Adj s z})
    (exc : NoSinkAbsorption G D n) (U : Finset V) (size : U.card = n-1) :
    26*k+1 ≤ #{x ∈ U | 114 < #(out G.Adj univ x) ∧ 25 < #(out G.Adj Uᶜ x)} := by
  have h := many_with_outside_room (g := 114) (e := 25) host tour (by omega) (by omega)
    leaves exc U (by omega) (by omega)
  omega

#print axioms branch_pool
end SumnerLowDegree.GreedyAbsorption
