import ParentWindow

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.HallCut
open Degrees

/-- Each active parent outside `P` accounts for at least one leaf outside
the demand of `P`. -/
theorem card_demands_add_parent_card_le {A B : Type} [Fintype A]
    [DecidableEq A] [DecidableEq B] (parent : A → B) (P : Finset B) :
    (demands parent P).card + (univ.image parent).card ≤ Fintype.card A + P.card := by
  let S := demands parent P
  have cover : univ.image parent ⊆ P ∪ Sᶜ.image parent := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := mem_image.mp hx
    by_cases hl : parent l ∈ P
    · exact mem_union_left _ hl
    · exact mem_union_right _ (mem_image_of_mem _ (mem_compl.mpr fun hs =>
        hl (mem_filter.mp hs).2))
  have total := (card_le_card cover).trans (card_union_le _ _)
  have remaining : (Sᶜ.image parent).card ≤ Sᶜ.card := card_image_le
  rw [card_compl] at remaining
  have demandCard := card_le_univ S
  change S.card + (univ.image parent).card ≤ Fintype.card A + P.card
  omega

/-- The extra unit in the lower bound on twice the union size allows for
rounding when comparing the union size with the demand. -/
theorem card_demands_le_of_parent_union_bound {A B : Type} [Fintype A]
    [DecidableEq A] [DecidableEq B] (parent : A → B) {P : Finset B} {u : ℕ}
    (active : P ⊆ univ.image parent)
    (bound : 2*u + (univ.image parent).card + 1 ≥ 2*Fintype.card A + P.card) :
    (demands parent P).card ≤ u := by
  have demand := card_demands_add_parent_card_le parent P
  have subsetCard := card_le_card active
  omega

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj]
  {L : Finset W}

/-- Hall extends a fixed retained copy whenever the out-neighbor union of
any nonempty family of active parents satisfies the prefix bound. -/
theorem embeds_of_prefix_parent_union (plan : LeafPlan D L)
    (sink : ∀ l, plan.sink l = true)
    (f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G)
    (hf : Function.Injective f)
    (bound : ∀ P : Finset V, P.Nonempty → P ⊆ univ.image (fun l => f (plan.parent l)) →
      2*(P.biUnion (out G.Adj (coreImage (fun a => f a))ᶜ)).card +
        (univ.image plan.parent).card + 1 ≥ 2*L.card + P.card) : Embeds D G := by
  classical
  let parent := fun l => f (plan.parent l)
  let option := out G.Adj (coreImage (fun a => f a))ᶜ
  by_contra bad
  obtain ⟨P, active, deficit, _, _⟩ := exists_minimal_weighted_deficiency parent option (by
    rintro ⟨g, injective, allowed⟩
    apply bad (extends_core_matching plan f hf g injective _)
    intro l
    simpa only [slots, label, sink, if_true] using allowed l)
  have nonempty : P.Nonempty := by
    by_contra! empty
    subst P
    simp [demands] at deficit
  have size : (univ.image parent).card = (univ.image plan.parent).card := by
    rw [show parent = (fun a => f a) ∘ plan.parent from rfl, ← image_image,
      card_image_of_injective _ hf]
  have unionBound := bound P nonempty active
  rw [← size, ← Fintype.card_coe (s := L)] at unionBound
  exact (not_le_of_gt deficit) (card_demands_le_of_parent_union_bound parent active unionBound)

/-- One witnessing out-score is enough for each family of active parents. -/
theorem embeds_of_prefix_parent_vertex (plan : LeafPlan D L)
    (sink : ∀ l, plan.sink l = true)
    (f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G)
    (hf : Function.Injective f)
    (bound : ∀ P : Finset V, P.Nonempty → P ⊆ univ.image (fun l => f (plan.parent l)) →
      ∃ z ∈ P, 2*(out G.Adj (coreImage (fun a => f a))ᶜ z).card +
        (univ.image plan.parent).card + 1 ≥ 2*L.card + P.card) : Embeds D G := by
  apply embeds_of_prefix_parent_union plan sink f hf
  intro P nonempty active
  obtain ⟨z, hz, score⟩ := bound P nonempty active
  have leUnion := card_le_card (subset_biUnion_of_mem (out G.Adj (coreImage (fun a => f a))ᶜ) hz)
  omega

#print axioms card_demands_add_parent_card_le
#print axioms card_demands_le_of_parent_union_bound
#print axioms embeds_of_prefix_parent_union
#print axioms embeds_of_prefix_parent_vertex

end SumnerLowDegree.HallCut
