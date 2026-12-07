import Eight
import ThreeFour
import TwoFive
open Sumner.Eight Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient degree_sum_finset core_isTree leaf_parent_exists
  exists_outDeg_ge_n_sub_one exists_inDeg_ge_n_sub_one no_adjacent_leaves unique_neighbor
  adj_or_rev_tourn not_adj_rev_tourn ne_of_adj_tourn two_mul_sum_inDeg_finset two_mul_sum_outDeg_finset
  embeds_of_master_hall_criterion leaf_partition_sum from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Seven
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj]

variable {D G} {n : ℕ} (hn : 2 ≤ n) (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2*n-2) (hG : G.IsTournament) (hc : 2 ≤ n-(leaves D).card)

include hn hW hD hV hG hc in
theorem embeds_edge_profiles (hk : (leaves D).card = 7)
    (hun : (∑ p ∈ core D, pos D p)≤1 ∨ (∑ p ∈ core D, neg D p)≤1) (hs : semi G (n-1-4))
    (hunit : ∀ p ∈ core D, pos D p + neg D p ≤ 1) : Embeds D G := by
  classical
  let C := core D
  let P := pos D
  let Q := neg D
  let X := ∑ p ∈ C, P p
  let Y := ∑ p ∈ C, Q p
  have partition := leaf_partition_sum D hW hD hc
  change (leaves D).card = ∑ p ∈ C, (P p + Q p) at partition
  rw [sum_add_distrib] at partition
  change (leaves D).card = X + Y at partition
  have hcount (A : Finset W) (f : W → ℕ) (hf : ∀ p ∈ A, f p ≤ 1) :
      ∑ p ∈ A, f p ≤ A.card := by
    calc
      _ ≤ ∑ _p ∈ A, 1 := sum_le_sum hf
      _ = _ := by simp
  have hpin (f : W → ℕ) (r : W) (hr : r ∈ C) (hp : 0 < f r)
      (A : Finset W) (hA : A ⊆ C) (hnr : r ∉ A) : (∑ p ∈ A, f p) < ∑ p ∈ C, f p := by
    have sub : A ⊆ C.erase r := fun p h => mem_erase.mpr ⟨fun eq => hnr (eq ▸ h), hA h⟩
    have le := sum_le_sum_of_subset (f := f) sub
    have eq := add_sum_erase C f hr
    omega
  change X≤1 ∨ Y≤1 at hun
  by_cases ho : 0 < X ∧ (X ≤ Y ∨ Y = 0)
  · obtain ⟨r,hr,hrp⟩ := supported (f := P) (C := C) ho.1
    refine embeds_of_master_hall_criterion hn (by decide : 1 ≤ 4) D hW hD G hV hG hs
      (show 4 ≤ (leaves D).card by omega) hc r (mem_filter.mp hr).2 true ?_
    dsimp only
    intro d hd _ A B hA hB _ hnot _ _ _ capA capB
    change (∑ p ∈ A, P p) + (∑ p ∈ B, Q p) < (leaves D).card-d
    have pa := hpin P r hr hrp A hA (hnot rfl)
    have qb := sum_le_sum_of_subset (f := Q) hB
    change (∑ p ∈ B, Q p) ≤ Y at qb
    change (∑ p ∈ A, P p) < X at pa
    have ap := hcount A P fun p hp => by have := hunit p (hA hp); change pos D p ≤ 1; omega
    have bq := hcount B Q fun p hp => by have := hunit p (hB hp); change neg D p ≤ 1; omega
    by_cases dz : d = 0
    · omega
    rw [partition]
    have := ap.trans (parent_bound _ _ _ capA)
    have := bq.trans (parent_bound _ _ _ capB)
    omega
  · have hy : 0 < Y := by omega
    obtain ⟨r,hr,hrq⟩ := supported (f := Q) (C := C) hy
    refine embeds_of_master_hall_criterion hn (by decide : 1 ≤ 4) D hW hD G hV hG hs
      (show 4 ≤ (leaves D).card by omega) hc r (mem_filter.mp hr).2 false ?_
    dsimp only
    intro d hd _ A B hA hB _ _ hnot _ _ capA capB
    change (∑ p ∈ A, P p) + (∑ p ∈ B, Q p) < (leaves D).card-d
    have qb := hpin Q r hr hrq B hB (hnot rfl)
    have pa := sum_le_sum_of_subset (f := P) hA
    change (∑ p ∈ A, P p) ≤ X at pa
    change (∑ p ∈ B, Q p) < Y at qb
    have ap := hcount A P fun p hp => by have := hunit p (hA hp); change pos D p ≤ 1; omega
    have bq := hcount B Q fun p hp => by have := hunit p (hB hp); change neg D p ≤ 1; omega
    by_cases dz : d = 0
    · omega
    have := ap.trans (parent_bound _ _ _ capA)
    have := bq.trans (parent_bound _ _ _ capB)
    omega


include hW hD hV hG hc in
theorem embeds_seven_H2 (cap : n+4 ≤ 3*(leaves D).card)
    (hk : (leaves D).card=7) (hs : semi G (n-5))
    (unit : ∀ w ∈ core D, pos D w + neg D w ≤ 1) : Embeds D G := by
  classical
  have part := leaf_partition_sum D hW hD hc
  change (leaves D).card = ∑ p ∈ core D, (pos D p + neg D p) at part
  rw [sum_add_distrib] at part
  have hn : 2≤n := by omega
  by_cases h : (∑ w∈core D,pos D w)=3 ∨ (∑ w∈core D,pos D w)=4
  · exact Repair.embeds_three_four_H2 hW hD hV hG hc cap hk hs unit h
  by_cases k : (∑ w∈core D,pos D w)=2 ∨ (∑ w∈core D,pos D w)=5
  · exact Five.embeds_two_five_both hn hW hD hV hG hc hk hs unit k
  exact embeds_edge_profiles hn hW hD hV hG hc hk (by omega) (by simpa [Nat.sub_sub] using hs) unit
end Sumner.Seven
#check Sumner.Seven.embeds_seven_H2
#print axioms Sumner.Seven.embeds_seven_H2
