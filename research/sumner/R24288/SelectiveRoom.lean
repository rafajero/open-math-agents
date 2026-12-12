import OrderedTwoFans

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.FanResidual
open Degrees

/-- Vertices outside the retained copy that precede all parents in the Hall witness. -/
def commonPredecessorsOutside {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (C Q : Finset V) : Finset V :=
  Cᶜ.filter fun x => ∀ p ∈ Q, G.Adj x p

@[simp] theorem mem_commonPredecessorsOutside
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    {C Q : Finset V} {x : V} :
    x ∈ commonPredecessorsOutside G C Q ↔ x ∉ C ∧ ∀ p ∈ Q, G.Adj x p := by
  rw [commonPredecessorsOutside, mem_filter, mem_compl]

theorem commonPredecessorsOutside_card_of_deficiency
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    {n j w : ℕ} (tour : G.IsTournament) (host : Fintype.card V = 2 * n - 2)
    (C Q : Finset V) (coreSize : C.card = n - j) (parents : Q ⊆ C)
    (leafCount : j ≤ n) (deficient : (Q.biUnion (out G.Adj Cᶜ)).card < w) :
    n + j - 1 - w ≤ (commonPredecessorsOutside G C Q).card := by
  classical
  let N := Q.biUnion (out G.Adj Cᶜ)
  have sub : N ⊆ Cᶜ := by
    intro x hx
    obtain ⟨p, _, xp⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp xp).1
  have eq : commonPredecessorsOutside G C Q = Cᶜ \ N := by
    ext x
    change x ∈ Cᶜ.filter (fun z => ∀ p ∈ Q, G.Adj z p) ↔ x ∈ Cᶜ \ N
    rw [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨outside, all⟩
      refine ⟨outside, ?_⟩
      intro hx
      obtain ⟨p, hp, win⟩ := mem_biUnion.mp hx
      have ne : x ≠ p := fun e => mem_compl.mp outside (e.symm ▸ parents hp)
      exact (tour.2 x p ne).mp (all p hp) (mem_filter.mp win).2
    · rintro ⟨outside, excludes⟩
      refine ⟨outside, fun p hp => ?_⟩
      have ne : x ≠ p := fun e => mem_compl.mp outside (e.symm ▸ parents hp)
      exact (tour.2 x p ne).mpr fun win =>
        excludes (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨outside, win⟩⟩)
  rw [eq, card_sdiff_of_subset sub, card_compl, host, coreSize]
  change N.card < w at deficient
  omega

/-- With `L` vertices retained, a maximum component size of `j + L - w + 1`
allows the residual forest to be embedded among the deficient parents' common predecessors. -/
theorem pack_small_components_of_hall_deficiency
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n j w L : ℕ} (ih : Induction.SmallerSumner n) (tree : IsOrientedTree D)
    (tour : G.IsTournament) (host : Fintype.card V = 2 * n - 2)
    (A : Finset W) (size : A.card = n - L) (removed : 0 < L) (removed_le : L ≤ n)
    (C Q : Finset V) (coreSize : C.card = n - j) (parents : Q ⊆ C)
    (leafCount : j ≤ n) (demand : w ≤ j)
    (deficient : (Q.biUnion (out G.Adj Cᶜ)).card < w)
    (pieces : HasSmallPieces D A (j + L - w + 1)) :
    ∃ f : Digraph.Hom (⟨fun a b : A => D.Adj a.val b.val⟩ : Digraph A)
        (⟨fun a b : commonPredecessorsOutside G C Q => G.Adj a.val b.val⟩ :
          Digraph (commonPredecessorsOutside G C Q)), Function.Injective f := by
  have room := commonPredecessorsOutside_card_of_deficiency tour host C Q coreSize
    parents leafCount deficient
  exact pack_small_components ih tree tour A (commonPredecessorsOutside G C Q)
    (by omega) pieces (by omega)

/-- Placing the pieces in decreasing order adds the number of omitted vertices in
strictly smaller pieces to the size limit. For a partition, this is the total size
of the strictly smaller pieces. -/
theorem pack_ordered_components_of_hall_deficiency
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n j w L : ℕ} (ih : Induction.SmallerSumner n) (tree : IsOrientedTree D)
    (tour : G.IsTournament) (host : Fintype.card V = 2 * n - 2)
    (A : Finset W) (size : A.card = n - L) (removed : 0 < L) (removed_le : L ≤ n)
    (C Q : Finset V) (coreSize : C.card = n - j) (parents : Q ⊆ C)
    (leafCount : j ≤ n) (demand : w ≤ j)
    (deficient : (Q.biUnion (out G.Adj Cᶜ)).card < w)
    (blocks : Finset (Finset W))
    (contained : ∀ B ∈ blocks, B ⊆ A)
    (cover : ∀ x ∈ A, ∃ B ∈ blocks, x ∈ B)
    (separated : ∀ B ∈ blocks, ∀ x ∈ B, ∀ y ∈ A \ B, ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (sizes : ∀ B ∈ blocks, B.card ≤ j + L - w + 1 + (A \ atLeastSize blocks B.card).card) :
    ∃ f : Digraph.Hom (⟨fun a b : A => D.Adj a.val b.val⟩ : Digraph A)
        (⟨fun a b : commonPredecessorsOutside G C Q => G.Adj a.val b.val⟩ :
          Digraph (commonPredecessorsOutside G C Q)), Function.Injective f := by
  have room := commonPredecessorsOutside_card_of_deficiency tour host C Q coreSize
    parents leafCount deficient
  apply pack_by_available_room ih tree tour A (commonPredecessorsOutside G C Q) (by omega)
  apply fits_of_ordered_cover blocks cover separated
  intro B hB
  have sub : atLeastSize blocks B.card ⊆ A := by
    intro x hx
    obtain ⟨E, hE, xe⟩ := mem_biUnion.mp hx
    exact contained E (mem_filter.mp hE).1 xe
  have partition := card_sdiff_add_card_eq_card sub
  have cap := sizes B hB
  omega

/-- For a partition, the extra room is exactly the sum of the sizes of the smaller blocks. -/
theorem card_outside_atLeastSize_eq_sum_smaller {W : Type} [DecidableEq W]
    (A : Finset W) (blocks : Finset (Finset W)) (t : ℕ)
    (contained : ∀ B ∈ blocks, B ⊆ A)
    (cover : ∀ x ∈ A, ∃ B ∈ blocks, x ∈ B)
    (disjoint : (blocks : Set (Finset W)).PairwiseDisjoint id) :
    (A \ atLeastSize blocks t).card = ∑ B ∈ blocks.filter (fun B => B.card < t), B.card := by
  let smaller := blocks.filter fun B => B.card < t
  have eq : A \ atLeastSize blocks t = smaller.biUnion id := by
    ext x
    rw [mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨xa, noLarge⟩
      obtain ⟨B, hB, xb⟩ := cover x xa
      refine ⟨B, mem_filter.mpr ⟨hB, ?_⟩, xb⟩
      exact lt_of_not_ge fun large => noLarge (mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, large⟩, xb⟩)
    · rintro ⟨B, hB, xb⟩
      obtain ⟨member, size⟩ := mem_filter.mp hB
      refine ⟨contained B member xb, ?_⟩
      intro hx
      obtain ⟨E, hE, xe⟩ := mem_biUnion.mp hx
      obtain ⟨memberE, sizeE⟩ := mem_filter.mp hE
      have ne : B ≠ E := fun e => (not_le_of_gt size) (e.symm ▸ sizeE)
      exact disjoint_left.mp (disjoint member memberE ne) xb xe
  rw [eq, card_biUnion (fun _ hB _ hE ne =>
    disjoint (mem_filter.mp hB).1 (mem_filter.mp hE).1 ne)]
  rfl

/-- Assign distinct images to the retained parents' leaves, leaving the common
predecessors available. The parent's position cannot consume one of its own outputs. -/
theorem match_sink_leaves_outside_common_predecessors
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : Digraph V} [DecidableRel G.Adj] (tour : G.IsTournament) (C Q Z : Finset V)
    (parent : I → V) (selected : ∀ i, parent i ∈ Q) (used : ∀ i, parent i ∈ Z)
    (degree : ∀ i, Z.card + Fintype.card I ≤ (out G.Adj univ (parent i)).card + 1) :
    ∃ place : I → V, Function.Injective place ∧ ∀ i,
      place i ∉ Z ∧ place i ∉ commonPredecessorsOutside G C Q ∧ G.Adj (parent i) (place i) := by
  let options (i : I) := out G.Adj Zᶜ (parent i)
  have enough (i : I) : Fintype.card I ≤ (options i).card := by
    have split : out G.Adj univ (parent i) = out G.Adj Z (parent i) ∪ options i := by
      simp only [out, options, ← filter_union, union_compl]
    have inside : out G.Adj Z (parent i) ⊆ Z.erase (parent i) := by
      intro x hx
      obtain ⟨xz, px⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨fun eq => tour.1 (parent i) (eq ▸ px), xz⟩
    have bound := card_le_card inside
    rw [card_erase_of_mem (used i)] at bound
    have total := card_union_le (out G.Adj Z (parent i)) (options i)
    rw [← split] at total
    have pos := card_pos.mpr (show Z.Nonempty from ⟨parent i, used i⟩)
    have high := degree i
    omega
  have hall (S : Finset I) : S.card ≤ (S.biUnion options).card := by
    by_cases empty : S = ∅
    · simp [empty]
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr empty
      have sub : options i ⊆ S.biUnion options := fun x hx => mem_biUnion.mpr ⟨i, hi, hx⟩
      exact (card_le_univ S).trans ((enough i).trans (card_le_card sub))
  obtain ⟨place, inj, allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  refine ⟨place, inj, fun i => ?_⟩
  obtain ⟨free, edge⟩ := mem_filter.mp (allowed i)
  refine ⟨mem_compl.mp free, ?_, edge⟩
  intro incoming
  have back := (mem_commonPredecessorsOutside.mp incoming).2 _ (selected i)
  have ne : place i ≠ parent i := fun eq => tour.1 (parent i) (eq ▸ back)
  exact (tour.2 (place i) (parent i) ne).mp back edge

/-- Reattach the residual forest to a retained copy when all boundary edges enter
parents of the Hall witness and the retained images avoid the common predecessors. -/
theorem embeds_of_common_predecessor_packing
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj]
    (A : Finset W) (C Q : Finset V)
    (retained : Digraph.Hom (⟨fun a b : ↥(Aᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Aᶜ)) G)
    (retainedInj : Function.Injective retained)
    (avoids : ∀ p, retained p ∉ commonPredecessorsOutside G C Q)
    (boundary : ∀ a ∈ A, ∀ p : ↥(Aᶜ),
      ¬ D.Adj p.val a ∧ (D.Adj a p.val → retained p ∈ Q))
    (residual : Digraph.Hom (⟨fun a b : A => D.Adj a.val b.val⟩ : Digraph A)
      (⟨fun a b : commonPredecessorsOutside G C Q => G.Adj a.val b.val⟩ :
        Digraph (commonPredecessorsOutside G C Q)))
    (residualInj : Function.Injective residual) : Embeds D G := by
  let f (x : W) : V := if h : x ∈ A then (residual ⟨x, h⟩).val else retained ⟨x, mem_compl.mpr h⟩
  have inForest (x : W) (hx : x ∈ A) : f x = (residual ⟨x, hx⟩).val := dif_pos hx
  have inRetained (x : W) (hx : x ∉ A) : f x = retained ⟨x, mem_compl.mpr hx⟩ := dif_neg hx
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro x y edge
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [inForest x hx, inForest y hy]
      exact residual.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) edge
    · rw [inForest x hx, inRetained y hy]
      have inQ := (boundary x hx ⟨y, mem_compl.mpr hy⟩).2 edge
      exact (mem_commonPredecessorsOutside.mp (residual ⟨x, hx⟩).property).2 _ inQ
    · exact ((boundary y hy ⟨x, mem_compl.mpr hx⟩).1 edge).elim
    · rw [inRetained x hx, inRetained y hy]
      exact retained.map_adj' (u := ⟨x, mem_compl.mpr hx⟩) (v := ⟨y, mem_compl.mpr hy⟩) edge
  · intro x y eq
    change f x = f y at eq
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [inForest x hx, inForest y hy] at eq
      exact congrArg Subtype.val (residualInj (Subtype.ext eq))
    · rw [inForest x hx, inRetained y hy] at eq
      exact (avoids ⟨y, mem_compl.mpr hy⟩ (eq ▸ (residual ⟨x, hx⟩).property)).elim
    · rw [inRetained x hx, inForest y hy] at eq
      exact (avoids ⟨x, mem_compl.mpr hx⟩ (eq.symm ▸ (residual ⟨y, hy⟩).property)).elim
    · rw [inRetained x hx, inRetained y hy] at eq
      exact congrArg Subtype.val (retainedInj eq)

#print axioms mem_commonPredecessorsOutside
#print axioms commonPredecessorsOutside_card_of_deficiency
#print axioms pack_small_components_of_hall_deficiency
#print axioms pack_ordered_components_of_hall_deficiency
#print axioms card_outside_atLeastSize_eq_sum_smaller
#print axioms match_sink_leaves_outside_common_predecessors
#print axioms embeds_of_common_predecessor_packing

end SumnerLowDegree.FanResidual
