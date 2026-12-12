import PrefixHall

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.HallCut
open Degrees

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] {L : Finset W} {n : ℕ}

/-- A core copy in a prefix with the additional unit for sets of at least two
parents extends to all sink leaves when there are at least two active parents. -/
theorem embeds_of_prefix_bonus
    (pat : Fintype.card W = n) (host : Fintype.card V = 2 * n - 2)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true)
    (parents : 2 ≤ (univ.image plan.parent).card) (U : Finset V)
    (prefixSize : U.card = n - L.card + (univ.image plan.parent).card)
    (bonus : ∀ P ⊆ U, P.Nonempty → ∀ Q ⊆ (univ : Finset V), Disjoint P Q →
      (∀ x ∈ P, out G.Adj univ x ⊆ P ∪ Q) →
      Fintype.card V + (if 2 ≤ P.card then 1 else 0) ≤ U.card + Q.card + (Q \ U).card)
    (core : ∃ f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G,
      Function.Injective f ∧ ∀ a, f a ∈ U) : Embeds D G := by
  obtain ⟨f, hf, fU⟩ := core
  let C := coreImage (fun a => f a)
  have csize : C.card = n - L.card := by
    rw [show C = univ.image (fun a => f a) from rfl,
      card_image_of_injective _ hf, card_univ, Fintype.card_coe, card_compl, pat]
  have cU : C ⊆ U := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact fU a
  let parent := fun l => f (plan.parent l)
  let option := out G.Adj Cᶜ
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
  have pC : P ⊆ C := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := mem_image.mp (active hx)
    exact mem_image_of_mem _ (mem_univ (plan.parent l))
  let B := P.biUnion option
  let Q := (C \ P) ∪ B
  have outside (x : V) (hx : x ∈ B) : x ∉ C := by
    obtain ⟨_, _, hx⟩ := mem_biUnion.mp hx
    exact mem_compl.mp (mem_filter.mp hx).1
  have disjoint : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x hx hq
    rcases mem_union.mp hq with h | h
    · exact (mem_sdiff.mp h).2 hx
    · exact outside x h (pC hx)
  have covers (x : V) (hx : x ∈ P) : out G.Adj univ x ⊆ P ∪ Q := by
    intro y hy
    by_cases yp : y ∈ P
    · exact mem_union_left _ yp
    by_cases yc : y ∈ C
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨yc, yp⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x, hx, mem_filter.mpr ⟨mem_compl.mpr yc, (mem_filter.mp hy).2⟩⟩))
  have outsidePrefix : Q \ U ⊆ B := by
    intro x hx
    obtain ⟨hq, hu⟩ := mem_sdiff.mp hx
    rcases mem_union.mp hq with h | h
    · exact (hu (cU (mem_sdiff.mp h).1)).elim
    · exact h
  have qSize := card_union_le (C \ P) B
  change Q.card ≤ (C \ P).card + B.card at qSize
  rw [card_sdiff_of_subset pC, csize] at qSize
  have qOutsideSize := card_le_card outsidePrefix
  have pSize := card_le_card pC
  rw [csize] at pSize
  have leafSize : L.card ≤ n := by rw [← pat]; exact card_le_univ L
  have demand := card_demands_add_parent_card_le parent P
  have activeSize : (univ.image parent).card = (univ.image plan.parent).card := by
    rw [show parent = (fun a => f a) ∘ plan.parent from rfl, ← image_image,
      card_image_of_injective _ hf]
  rw [activeSize, Fintype.card_coe] at demand
  have budget := bonus P (pC.trans cU) nonempty Q (subset_univ _) disjoint covers
  rw [host, prefixSize] at budget
  change B.card < (demands parent P).card at deficit
  by_cases multiple : 2 ≤ P.card
  · rw [if_pos multiple] at budget
    have bound : 2 * B.card + (univ.image parent).card + 1 ≥ 2 * Fintype.card L + P.card := by
      rw [activeSize, Fintype.card_coe]
      omega
    exact (not_le_of_gt deficit) (card_demands_le_of_parent_union_bound parent active bound)
  · rw [if_neg multiple] at budget
    have pPos := card_pos.mpr nonempty
    omega

#print axioms embeds_of_prefix_bonus
end SumnerLowDegree.HallCut
