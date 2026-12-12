import Early

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.Early
open Degrees HallCut Strip

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

/-- The Hall bound at each source parent can use its own free and occupied
prefix counts. Requests with strictly earlier parents are outside the Hall
demand whose earliest parent is the one under consideration. -/
theorem extend_sources_with_slack (plan : LeafPlan D L) (source : ∀ l, plan.sink l = false)
    (f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G)
    (hf : Function.Injective f) {r : V → ℤ} (bal : Balanced G r)
    (slack : ∀ l, let x := f (plan.parent l)
      (before r x ∩ coreImage (fun a => f a)).card + 2 * L.card ≤
        (before r x \ coreImage (fun a => f a)).card +
          2 * (univ.filter fun j => r (f (plan.parent j)) < r x).card + 1) :
    Embeds D G := by
  let C := coreImage (fun a => f a)
  let opt := plan.available G (fun a => f a)
  suffices hall : ∀ S : Finset L, S.card ≤ (S.biUnion opt).card by
    obtain ⟨g, gi, hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' opt).mp hall
    exact extends_core_matching plan f hf g gi hg
  intro S
  by_cases empty : S = ∅
  · simp [empty]
  obtain ⟨l, hl, first⟩ := exists_min_image S (fun j => r (f (plan.parent j)))
    (nonempty_iff_ne_empty.mpr empty)
  let x := f (plan.parent l)
  let Y := before r x
  have earlier := card_le_card (show
      (univ.filter fun j => r (f (plan.parent j)) < r x) ⊆ Sᶜ from
    fun j hj => mem_compl.mpr fun hjS => (not_lt.mpr (first j hjS)) (mem_filter.mp hj).2)
  rw [card_compl, Fintype.card_coe] at earlier
  have wins : inc G.Adj Y x ⊆ S.biUnion opt ∪ (Y ∩ C) := by
    intro y hy
    obtain ⟨hyY, arc⟩ := mem_filter.mp hy
    by_cases hyC : y ∈ C
    · exact mem_union_right _ (mem_inter.mpr ⟨hyY, hyC⟩)
    apply mem_union_left
    refine mem_biUnion.mpr ⟨l, hl, ?_⟩
    simpa only [opt, LeafPlan.available, slots, label, source, Bool.false_eq_true, if_false] using
      (show y ∈ inc G.Adj Cᶜ x from mem_filter.mpr ⟨mem_compl.mpr hyC, arc⟩)
  have wins_count := (card_le_card wins).trans (card_union_le _ _)
  have half : Y.card ≤ 2 * (inc G.Adj Y x).card := bal.left x
  have prefix_card := card_sdiff_add_card_inter Y C
  have demand : S.card ≤ L.card := by simpa using card_le_univ S
  have room : (Y ∩ C).card + 2 * L.card ≤ (Y \ C).card +
      2 * (univ.filter fun j => r (f (plan.parent j)) < r x).card + 1 := slack l
  omega

/-- The occupied prefix is covered by the base and by exceptional vertices
charged to earlier owners. The parent itself and the strictly later base
vertices are unavailable to the prefix. -/
theorem occupied_prefix_le {r : V → ℤ} {C X : Finset V} {x : V}
    (owner : V → V) (load : V → ℕ)
    (base : x ∈ C \ X)
    (early : ∀ y ∈ X, r (owner y) < r y)
    (budget : ∀ u, (X.filter fun y => owner y = u).card ≤ load u) :
    (before r x ∩ C).card + (after r x ∩ (C \ X)).card + 1 ≤
      (C \ X).card + ∑ u ∈ before r x, load u := by
  let Y := before r x
  let A := Y ∩ X
  let B := C \ X
  let T := after r x ∩ B
  have fiber := card_eq_sum_card_fiberwise (s := A) (t := Y) (f := owner) (by
    intro y hy
    obtain ⟨hyY, hyX⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (early y hyX) (mem_filter.mp hyY).2⟩)
  have charged : A.card ≤ ∑ u ∈ Y, load u := by
    rw [fiber]
    exact sum_le_sum (fun u _ =>
      (card_le_card (filter_subset_filter (fun y => owner y = u) inter_subset_right)).trans
        (budget u))
  have cover : Y ∩ C ⊆ (Y ∩ B) ∪ A := by
    intro y hy
    obtain ⟨hyY, hyC⟩ := mem_inter.mp hy
    by_cases hyX : y ∈ X
    · exact mem_union_right _ (mem_inter.mpr ⟨hyY, hyX⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨hyY, mem_sdiff.mpr ⟨hyC, hyX⟩⟩)
  have covered := (card_le_card cover).trans (card_union_le _ _)
  have outside : insert x T ⊆ B \ Y := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hyT
    · exact mem_sdiff.mpr ⟨base, fun h => lt_irrefl _ (mem_filter.mp h).2⟩
    obtain ⟨later, hyB⟩ := mem_inter.mp hyT
    exact mem_sdiff.mpr ⟨hyB, fun h => lt_asymm (mem_filter.mp later).2 (mem_filter.mp h).2⟩
  have missing := card_le_card outside
  have hxT : x ∉ T := fun h => lt_irrefl _ (mem_filter.mp (mem_inter.mp h).1).2
  rw [card_insert_of_notMem hxT] at missing
  have base_card := card_sdiff_add_card_inter B Y
  rw [inter_comm B Y] at base_card
  change (Y ∩ C).card + T.card + 1 ≤ B.card + ∑ u ∈ Y, load u
  omega

/-- A prefix may carry variable exceptional loads. The cumulative excess
over twice the earlier source requests can be covered by strictly later base
vertices, extra free sites before the parent, and the integral Hall margin. -/
theorem extend_sources_with_compensation (plan : LeafPlan D L) (source : ∀ l, plan.sink l = false)
    (f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G)
    (hf : Function.Injective f) {r : V → ℤ} (bal : Balanced G r)
    (X : Finset V) (owner : V → V) (load : V → ℕ) (extra : L → ℕ)
    (real : ∀ l, f (plan.parent l) ∉ X)
    (early : ∀ y ∈ X, r (owner y) < r y)
    (budget : ∀ u, (X.filter fun y => owner y = u).card ≤ load u)
    (room : ∀ l, let x := f (plan.parent l)
      let C := coreImage (fun a => f a)
      2 * L.card + (C \ X).card + extra l ≤ (before r x \ C).card + 1)
    (paid : ∀ l, let x := f (plan.parent l)
      let C := coreImage (fun a => f a)
      ∑ u ∈ before r x, load u ≤
        2 * (univ.filter fun j => r (f (plan.parent j)) < r x).card +
          (after r x ∩ (C \ X)).card + extra l + 1) :
    Embeds D G := by
  apply extend_sources_with_slack plan source f hf bal
  intro l
  have parent_mem : f (plan.parent l) ∈ coreImage (fun a => f a) :=
    mem_image_of_mem _ (mem_univ _)
  have occupied := occupied_prefix_le owner load (mem_sdiff.mpr ⟨parent_mem, real l⟩)
    early budget
  have available := room l
  have compensated := paid l
  dsimp only at available compensated ⊢
  omega

#print axioms extend_sources_with_slack
#print axioms occupied_prefix_le
#print axioms extend_sources_with_compensation

end SumnerLowDegree.Early
