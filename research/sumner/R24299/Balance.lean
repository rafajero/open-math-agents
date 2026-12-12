import HallCutLeaves

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.HallCut
open Degrees

/-- An active parent lost when restricting from `T` to `S` accounts for
at least one leaf in `T \ S`. -/
theorem card_add_card_parent_le {A B : Type} [DecidableEq A] [DecidableEq B]
    (parent : A → B) {S T : Finset A} (sub : S ⊆ T) :
    S.card + (T.image parent).card ≤ T.card + (S.image parent).card := by
  have cover : T.image parent = S.image parent ∪ (T \ S).image parent := by
    rw [← image_union, union_sdiff_of_subset sub]
  have total := card_union_le (S.image parent) ((T \ S).image parent)
  rw [← cover] at total
  have rest : ((T \ S).image parent).card ≤ (T \ S).card := card_image_le
  rw [card_sdiff_of_subset sub] at rest
  have size := card_le_card sub
  omega

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

/-- The leaves in the plan with a given orientation. -/
def LeafPlan.leavesOf (plan : LeafPlan D L) (dir : Bool) : Finset L :=
  univ.filter (fun l => plan.sink l = dir)

/-- The available images of a deferred leaf in the complement of a fixed
core copy. -/
def LeafPlan.available (plan : LeafPlan D L) (G : Digraph V) [DecidableRel G.Adj]
    (f : ↥(Lᶜ) → V) (l : L) : Finset V :=
  slots G (coreImage f)ᶜ (label plan f l)

/-- Opposite leaf orientations at the same parent supply every free vertex
of a tournament. -/
theorem available_union_eq_compl_of_common_parent
    (tour : G.IsTournament) (plan : LeafPlan D L) (f : ↥(Lᶜ) → V)
    {A : Finset L} {a b : L} (ha : a ∈ A) (hb : b ∈ A)
    (source : plan.sink a = false) (sink : plan.sink b = true)
    (parent : plan.parent a = plan.parent b) :
    A.biUnion (plan.available G f) = (coreImage f)ᶜ := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp hx
    exact slots_subset _ _ hl
  · intro x hx
    have used : f (plan.parent b) ∈ coreImage f := mem_image_of_mem _ (mem_univ _)
    have ne : f (plan.parent b) ≠ x := fun e => mem_compl.mp hx (e ▸ used)
    by_cases arc : G.Adj (f (plan.parent b)) x
    · refine mem_biUnion.mpr ⟨b, hb, ?_⟩
      simp only [LeafPlan.available, slots, label, sink, if_true, out, mem_filter]
      exact ⟨hx, arc⟩
    · have rev := (tour.2 _ _ ne.symm).mpr arc
      refine mem_biUnion.mpr ⟨a, ha, ?_⟩
      simp only [LeafPlan.available, slots, label, source, Bool.false_eq_true, if_false,
        inc, mem_filter, parent]
      exact ⟨hx, rev⟩

/-- Extend a fixed core copy in a tournament. Write `c` for the core size.
Each orientation has at least `c - 1` distinct active parents. The pure
union bounds apply to a single orientation, and the mixed union bound
applies when the two parent sets are disjoint. -/
theorem embeds_of_mixed_parent_union_bounds
    (tour : G.IsTournament) (plan : LeafPlan D L)
    (f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G)
    (hf : Function.Injective f)
    (core : 3 ≤ (Lᶜ).card)
    (capacity : L.card ≤ ((coreImage (fun a => f a))ᶜ).card)
    (many : ∀ dir, (Lᶜ).card - 1 ≤ ((plan.leavesOf dir).image plan.parent).card)
    (pure : ∀ dir (A : Finset L), A.Nonempty → A ⊆ plan.leavesOf dir →
      2 * (A.biUnion (plan.available G (fun a => f a))).card + (Lᶜ).card ≥
        2 * (plan.leavesOf dir).card + (A.image plan.parent).card)
    (mixed : ∀ (A B : Finset L), A.Nonempty → B.Nonempty →
      A ⊆ plan.leavesOf false → B ⊆ plan.leavesOf true →
      Disjoint (A.image plan.parent) (B.image plan.parent) →
      2 * ((A ∪ B).biUnion (plan.available G (fun a => f a))).card + 2 * (Lᶜ).card ≥
        2 * ((plan.leavesOf false).card + (plan.leavesOf true).card) +
          (A.image plan.parent).card + (B.image plan.parent).card) : Embeds D G := by
  let option := plan.available G (fun a => f a)
  suffices hall : ∀ A : Finset L, A.card ≤ (A.biUnion option).card by
    obtain ⟨g, hg, allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' option).mp hall
    exact extends_core_matching plan f hf g hg allowed
  have pureHall (dir : Bool) (A : Finset L) (sub : A ⊆ plan.leavesOf dir) :
      A.card ≤ (A.biUnion option).card := by
    by_cases empty : A = ∅
    · simp [empty]
    have demand := card_add_card_parent_le plan.parent sub
    have active := card_le_card (image_subset_image sub (f := plan.parent))
    have bound := pure dir A (nonempty_iff_ne_empty.mpr empty) sub
    change 2 * (A.biUnion option).card + (Lᶜ).card ≥
      2 * (plan.leavesOf dir).card + (A.image plan.parent).card at bound
    have num := many dir
    omega
  intro S
  let A := S.filter (fun l => plan.sink l = false)
  let B := S.filter (fun l => plan.sink l = true)
  have subA : A ⊆ plan.leavesOf false := filter_subset_filter _ (subset_univ S)
  have subB : B ⊆ plan.leavesOf true := filter_subset_filter _ (subset_univ S)
  have partition : A ∪ B = S := by
    ext l
    simp only [A, B, mem_union, mem_filter]
    cases plan.sink l <;> simp
  by_cases emptyA : A = ∅
  · have eq : B = S := by simpa [emptyA] using partition
    simpa only [eq] using pureHall true B subB
  by_cases emptyB : B = ∅
  · have eq : A = S := by simpa [emptyB] using partition
    simpa only [eq] using pureHall false A subA
  by_cases apart : Disjoint (A.image plan.parent) (B.image plan.parent)
  · have parentCount : (A.image plan.parent).card + (B.image plan.parent).card ≤ (Lᶜ).card := by
      rw [← card_union_of_disjoint apart, ← Fintype.card_coe (s := Lᶜ)]
      exact card_le_univ _
    have leavesApart : Disjoint A B := disjoint_left.mpr fun l ha hb => by
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      simp [ha'] at hb'
    have count : A.card + B.card = S.card := by
      rw [← card_union_of_disjoint leavesApart, partition]
    have demandA := card_add_card_parent_le plan.parent subA
    have demandB := card_add_card_parent_le plan.parent subB
    have manyA := many false
    have manyB := many true
    have bound := mixed A B (nonempty_iff_ne_empty.mpr emptyA)
      (nonempty_iff_ne_empty.mpr emptyB) subA subB apart
    rw [partition] at bound
    change 2 * (S.biUnion option).card + 2 * (Lᶜ).card ≥
      2 * ((plan.leavesOf false).card + (plan.leavesOf true).card) +
        (A.image plan.parent).card + (B.image plan.parent).card at bound
    omega
  · obtain ⟨p, hpA, hpB⟩ := not_disjoint_iff.mp apart
    obtain ⟨a, ha, hpa⟩ := mem_image.mp hpA
    obtain ⟨b, hb, hpb⟩ := mem_image.mp hpB
    have cover : S.biUnion option = (coreImage (fun a => f a))ᶜ :=
      available_union_eq_compl_of_common_parent tour plan (fun a => f a)
        (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
        (hpa.trans hpb.symm)
    rw [cover]
    exact (show S.card ≤ L.card by simpa only [Fintype.card_coe] using card_le_univ S).trans capacity

#print axioms card_add_card_parent_le
#print axioms available_union_eq_compl_of_common_parent
#print axioms embeds_of_mixed_parent_union_bounds

end SumnerLowDegree.HallCut
