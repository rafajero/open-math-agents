import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped BigOperators

namespace SumnerLowDegree.TightWindows

variable {V J : Type*} [DecidableEq V]

private theorem card_union_inter_windows (M : Finset J) (W : J → Finset V)
    (disjoint : (M : Set J).PairwiseDisjoint W) (S : Finset V) :
    ((M.biUnion W) ∩ S).card = ∑ i ∈ M, (W i ∩ S).card := by
  rw [biUnion_inter]
  exact card_biUnion (fun _ hi _ hj ne =>
    (disjoint hi hj ne).mono inter_subset_left inter_subset_left)

/-- The equality case of the window count in Dross–Havet, Theorem 12, at one
fewer host position. `H` contains the hits and `L` the hits of leaves.
The maximal windows enter through disjointness and coverage of `F`. -/
theorem tight_window_count (P H F L : Finset V) (M : Finset J) (W : J → Finset V)
    {n k : ℕ} (positiveLeaves : 0 < k) (positions : P.card = n + k - 2)
    (hitsInPositions : H ⊆ P) (failures : F = P \ H) (hits : H.card < n)
    (leafHits : L.card ≤ k - 1) (disjoint : (M : Set J).PairwiseDisjoint W)
    (cover : F ⊆ M.biUnion W)
    (localBound : ∀ i ∈ M, (W i ∩ F).card ≤ (W i ∩ L).card) :
    H.card + 1 = n ∧ F.card = k - 1 ∧ L.card = k - 1 ∧ L ⊆ M.biUnion W ∧
      ∀ i ∈ M, (W i ∩ F).card = (W i ∩ L).card := by
  have partition : F.card + H.card = P.card := by
    rw [failures, card_sdiff_add_card_eq_card hitsInPositions]
  have failuresLower : k - 1 ≤ F.card := by omega
  have countF : F.card = ∑ i ∈ M, (W i ∩ F).card := by
    rw [← card_union_inter_windows M W disjoint F, inter_eq_right.mpr cover]
  have countL := card_union_inter_windows M W disjoint L
  have sumBound : (∑ i ∈ M, (W i ∩ F).card) ≤ ∑ i ∈ M, (W i ∩ L).card :=
    sum_le_sum localBound
  have coveredLeafBound : ((M.biUnion W) ∩ L).card ≤ L.card :=
    card_le_card inter_subset_right
  have allLeafBound : F.card ≤ ((M.biUnion W) ∩ L).card := by
    rw [countF, countL]
    exact sumBound
  have hitsExact : H.card + 1 = n := by omega
  have failuresExact : F.card = k - 1 := by omega
  have leavesExact : L.card = k - 1 := by omega
  have coverL : L ⊆ M.biUnion W := by
    have eq : (M.biUnion W) ∩ L = L :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact inter_eq_right.mp eq
  refine ⟨hitsExact, failuresExact, leavesExact, coverL, ?_⟩
  intro i hi
  apply le_antisymm (localBound i hi)
  by_contra! strict
  have sumStrict := sum_lt_sum localBound ⟨i, hi, strict⟩
  omega

/-- In a tight window the three local estimates in Claim 12.1 are equalities.
When `I` and `O` are the two neighborhoods of the pivot within the window,
the incoming part consists exactly of failures and the outgoing part of leaf hits. -/
theorem tight_window_neighborhoods (W F L I O : Finset V)
    (disjoint : Disjoint F L) (partition : I ∪ O = W) (failedIn : W ∩ F ⊆ I)
    (median : I.card ≤ O.card) (outLeaves : O.card ≤ (W ∩ L).card)
    (tight : (W ∩ F).card = (W ∩ L).card) :
    I = W ∩ F ∧ O = W ∩ L ∧ W.card = 2 * (W ∩ F).card := by
  have inBound := card_le_card failedIn
  have exactIn : I = W ∩ F := (eq_of_subset_of_card_le failedIn (by omega)).symm
  have leavesOut : W ∩ L ⊆ O := by
    intro x hx
    obtain ⟨hxW, hxL⟩ := mem_inter.mp hx
    rw [← partition, mem_union] at hxW
    refine hxW.resolve_left ?_
    intro hxI
    rw [exactIn] at hxI
    exact disjoint_left.mp disjoint (mem_inter.mp hxI).2 hxL
  have exactOut : O = W ∩ L := (eq_of_subset_of_card_le leavesOut outLeaves).symm
  have disjointLocal : Disjoint (W ∩ F) (W ∩ L) :=
    disjoint.mono inter_subset_right inter_subset_right
  have count : W.card = (W ∩ F).card + (W ∩ L).card := by
    calc
      W.card = (I ∪ O).card := congrArg Finset.card partition.symm
      _ = _ := by rw [exactIn, exactOut, card_union_of_disjoint disjointLocal]
  exact ⟨exactIn, exactOut, by omega⟩

#print axioms card_union_inter_windows
#print axioms tight_window_count
#print axioms tight_window_neighborhoods

end SumnerLowDegree.TightWindows
