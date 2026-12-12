import Balance
import Edges

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.HallCut
open Degrees

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

/-- A balanced ordering and a central core copy suffice to place both
orientations of leaves when each orientation uses at least `c - 1` parents. -/
theorem embeds_of_balanced_central_core (tour : G.IsTournament) (plan : LeafPlan D L)
    (f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G)
    (hf : Function.Injective f) (host : Fintype.card V = 2 * Fintype.card W - 2)
    (core : 3 ≤ (Lᶜ).card)
    (many : ∀ dir, (Lᶜ).card - 1 ≤ ((plan.leavesOf dir).image plan.parent).card)
    {r : V → ℤ} (bal : Strip.Balanced G r)
    (cen : Strip.Central r (coreImage (fun a => f a))
        (plan.leavesOf false).card (plan.leavesOf true).card) : Embeds D G := by
  let C := coreImage (fun a => f a)
  let parent := fun l => f (plan.parent l)
  let option := plan.available G (fun a => f a)
  have coreCard : C.card = (Lᶜ).card := by
    rw [show C = univ.image (fun a => f a) from rfl, card_image_of_injective _ hf,
      card_univ, Fintype.card_coe]
  have corePos : 1 ≤ C.card := by
    rw [coreCard]
    omega
  have leafCard : (plan.leavesOf false).card + (plan.leavesOf true).card = L.card := by
    have opposite : plan.leavesOf true = univ.filter (fun l => ¬ plan.sink l = false) := by
      ext l
      cases h : plan.sink l <;> simp [LeafPlan.leavesOf, h]
    rw [opposite, LeafPlan.leavesOf, card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
  have total := card_add_card_compl L
  have order : Fintype.card V = 2 * ((plan.leavesOf false).card +
      (plan.leavesOf true).card + C.card) - 2 := by
    rw [leafCard, coreCard, total, host]
  have capacity : L.card ≤ Cᶜ.card := by
    rw [card_compl, order, leafCard, coreCard]
    omega
  have imageCard (A : Finset L) : (A.image parent).card = (A.image plan.parent).card := by
    rw [show parent = (fun a => f a) ∘ plan.parent from rfl, ← image_image,
      card_image_of_injective _ hf]
  have inside (A : Finset L) : A.image parent ⊆ C := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem (fun a => f a) (mem_univ (plan.parent l))
  have covered {A E : Finset L} {dir : Bool} (sub : A ⊆ plan.leavesOf dir) (part : A ⊆ E)
      {x : V} (hx : x ∈ A.image parent) :
      slots G Cᶜ (x, dir) ⊆ E.biUnion option := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
    intro v hv
    refine mem_biUnion.mpr ⟨l, part hl, ?_⟩
    have hdir := (mem_filter.mp (sub hl)).2
    simpa only [option, LeafPlan.available, label, hdir] using hv
  apply embeds_of_mixed_parent_union_bounds tour plan f hf core capacity many
  · intro dir A hA sub
    change 2 * (A.biUnion option).card + (Lᶜ).card ≥
      2 * (plan.leavesOf dir).card + (A.image plan.parent).card
    rw [← coreCard, ← imageCard A]
    have neA : (A.image parent).Nonempty := hA.image _
    have opt := fun x (hx : x ∈ A.image parent) =>
      covered sub (Subset.refl _) hx
    cases dir with
    | false =>
      apply Strip.left_bound bal cen (inside A) neA
      intro x hx
      simpa only [slots, Bool.false_eq_true, if_false] using opt x hx
    | true =>
      apply Strip.right_bound bal cen (inside A) neA
      intro x hx
      simpa only [slots, if_true] using opt x hx
  · intro A B hA hB subA subB sep
    change 2 * ((A ∪ B).biUnion option).card + 2 * (Lᶜ).card ≥
      2 * ((plan.leavesOf false).card + (plan.leavesOf true).card) +
        (A.image plan.parent).card + (B.image plan.parent).card
    rw [← coreCard, ← imageCard A, ← imageCard B]
    have sep' : Disjoint (A.image parent) (B.image parent) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨a, ha, ea⟩ := mem_image.mp hx
      obtain ⟨b, hb, eb⟩ := mem_image.mp hy
      have eq : plan.parent a = plan.parent b := hf (ea.trans eb.symm)
      exact disjoint_left.mp sep (mem_image_of_mem _ ha) (eq.symm ▸ mem_image_of_mem plan.parent hb)
    apply Strip.mixed_bound bal cen order corePos (inside A) (hA.image _) _
      (inside B) (hB.image _) _ sep'
    · intro x hx
      simpa only [slots, Bool.false_eq_true, if_false] using
        covered subA subset_union_left hx
    · intro x hx
      simpa only [slots, if_true] using covered subB subset_union_right hx

#print axioms embeds_of_balanced_central_core

end SumnerLowDegree.HallCut
