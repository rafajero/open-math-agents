import GreedyPool
import PrefixHall

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.GreedyPool
open Degrees

variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

/-- In the greedy prefix bound, every predecessor of the witnessing parent in
`C \ P` pays for one additional vertex of the prefix. -/
theorem reserve_with_predecessors (tour : G.IsTournament) (r : ℕ) (fit : r ≤ Fintype.card V) :
    ∃ U : Finset V, U.card = r ∧ ∀ C ⊆ U, ∀ P ⊆ C, P.Nonempty →
      ∃ x ∈ P, Fintype.card V + P.card + (inc G.Adj (C \ P) x).card ≤
        r + C.card + 2 * (out G.Adj Cᶜ x).card := by
  obtain ⟨U, _, uc, good⟩ := exists_prefix tour univ r (by simpa)
  refine ⟨U, uc, ?_⟩
  intro C cu P pc nonempty
  obtain ⟨x, hx, Y, sy, yp, half⟩ := good P (pc.trans cu) nonempty
  refine ⟨x, hx, ?_⟩
  let wins := out G.Adj (Y ∩ C) x
  let predecessors := inc G.Adj (C \ P) x
  have outside := card_le_card (show Uᶜ ⊆ Y \ C from by
    intro y hy
    have notPrefix := mem_compl.mp hy
    exact mem_sdiff.mpr ⟨sy (mem_sdiff.mpr ⟨mem_univ _, notPrefix⟩),
      fun hc => notPrefix (cu hc)⟩)
  rw [card_compl, uc] at outside
  have winsInY : wins.card ≤ (Y ∩ C).card := card_le_card (filter_subset _ _)
  have partition := card_sdiff_add_card_inter Y C
  have splitWins := (card_le_card (show out G.Adj Y x ⊆ out G.Adj Cᶜ x ∪ wins from by
    intro y hy
    obtain ⟨hyY, arc⟩ := mem_filter.mp hy
    by_cases hyC : y ∈ C
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hyY, hyC⟩, arc⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr hyC, arc⟩))).trans
      (card_union_le _ _)
  have disjoint : Disjoint wins predecessors := by
    apply disjoint_left.mpr
    intro y hw hp
    have arc := (mem_filter.mp hw).2
    have reverse := (mem_filter.mp hp).2
    by_cases eq : x = y
    · subst y
      exact tour.1 x arc
    · exact (tour.2 x y eq).mp arc reverse
  have inside := card_le_card (show wins ∪ predecessors ⊆ C \ P from by
    intro y hy
    rcases mem_union.mp hy with hw | hp
    · obtain ⟨hyY, hyC⟩ := mem_inter.mp (mem_filter.mp hw).1
      exact mem_sdiff.mpr ⟨hyC, (mem_sdiff.mp (yp hyY)).2⟩
    · exact (mem_filter.mp hp).1)
  rw [card_union_of_disjoint disjoint, card_sdiff_of_subset pc] at inside
  have coreSize := card_le_card pc
  have hostSize := card_le_univ U
  change Fintype.card V + P.card + predecessors.card ≤
    r + C.card + 2 * (out G.Adj Cᶜ x).card
  omega

end SumnerLowDegree.GreedyPool

namespace SumnerLowDegree.HallCut
open Degrees
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj]
  {L : Finset W} {n d : ℕ}

/-- If every parent has at least `d` retained predecessors that carry no
removed leaf, an injective core copy in every prefix-sized set of
`c + h - 1 + d` vertices suffices to embed the full digraph. -/
theorem embeds_of_core_with_predecessors
    (pat : Fintype.card W = n) (host : Fintype.card V = 2 * n - 2)
    (tour : G.IsTournament) (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true)
    (pos : 0 < L.card) (small : L.card < n)
    (incoming : ∀ a ∈ univ.image plan.parent,
      ∃ I ⊆ (univ.image plan.parent)ᶜ, d ≤ I.card ∧ ∀ b ∈ I, D.Adj b.val a.val)
    (core : ∀ U : Finset V, U.card = n - L.card + (univ.image plan.parent).card - 1 + d →
      ∃ f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G,
        Function.Injective f ∧ ∀ a, f a ∈ U) : Embeds D G := by
  let A := univ.image plan.parent
  have parentCount : A.card ≤ L.card := card_image_le.trans (by simp)
  have retainedCount : Fintype.card ↥(Lᶜ) = n - L.card := by
    rw [Fintype.card_coe, card_compl, pat]
  obtain ⟨l, hl⟩ := card_pos.mp pos
  obtain ⟨I, iOutside, iCount, _⟩ := incoming (plan.parent ⟨l, hl⟩)
    (mem_image_of_mem _ (mem_univ _))
  have room := card_le_card iOutside
  change I.card ≤ Aᶜ.card at room
  rw [card_compl, retainedCount] at room
  have fit : n - L.card + A.card - 1 + d ≤ Fintype.card V := by omega
  obtain ⟨U, uc, reserve⟩ := GreedyPool.reserve_with_predecessors tour _ fit
  obtain ⟨f, hf, hu⟩ := core U uc
  let C := coreImage (fun a => f a)
  have size : C.card = n - L.card := by
    rw [show C = univ.image (fun a => f a) from rfl,
      card_image_of_injective _ hf, card_univ, retainedCount]
  have cu : C ⊆ U := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hu a
  apply embeds_of_prefix_parent_vertex plan sink f hf
  intro P nonempty sub
  have pc : P ⊆ C := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := mem_image.mp (sub hx)
    exact mem_image_of_mem _ (mem_univ (plan.parent l))
  obtain ⟨x, hx, bound⟩ := reserve C cu P pc nonempty
  refine ⟨x, hx, ?_⟩
  obtain ⟨m, _, rfl⟩ := mem_image.mp (sub hx)
  obtain ⟨J, jOutside, jCount, jArcs⟩ := incoming (plan.parent m)
    (mem_image_of_mem _ (mem_univ _))
  have preds := card_le_card (show J.image (fun a => f a) ⊆
      inc G.Adj (C \ P) (f (plan.parent m)) from by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ b), ?_⟩,
      f.map_adj' (jArcs b hb)⟩
    intro hP
    obtain ⟨l, _, e⟩ := mem_image.mp (sub hP)
    exact mem_compl.mp (jOutside hb) (mem_image.mpr ⟨l, mem_univ _, hf e⟩))
  rw [card_image_of_injective _ hf] at preds
  change 2 * (out G.Adj Cᶜ (f (plan.parent m))).card + A.card + 1 ≥
    2 * L.card + P.card
  omega

/-- Smaller instances of Sumner supply the core copy when at most `d + 1`
retained vertices carry no removed leaf. -/
theorem embeds_of_predecessor_coverage
    (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2 * n - 2) (tour : G.IsTournament)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true)
    (pos : 0 < L.card) (small : L.card < n)
    (incoming : ∀ a ∈ univ.image plan.parent,
      ∃ I ⊆ (univ.image plan.parent)ᶜ, d ≤ I.card ∧ ∀ b ∈ I, D.Adj b.val a.val)
    (coverage : n - L.card ≤ (univ.image plan.parent).card + d + 1) :
    Embeds D G := by
  apply embeds_of_core_with_predecessors pat host tour plan sink pos small incoming
  intro U uc
  have retainedCount : (Lᶜ).card = n - L.card := by rw [card_compl, pat]
  obtain ⟨l, hl⟩ := card_pos.mp pos
  have parentPos : 0 < (univ.image plan.parent).card :=
    card_pos.mpr ⟨_, mem_image_of_mem _ (mem_univ (⟨l, hl⟩ : L))⟩
  obtain ⟨f, hf⟩ := embeds_induced_forest_of_ih ih tree (A := Lᶜ)
    (by omega) (by omega) tour (U := U) (by omega) (by omega)
  exact ⟨⟨fun a => (f a).val, fun arc => f.map_adj' arc⟩,
    fun _ _ eq => hf (Subtype.ext eq), fun a => (f a).property⟩

end SumnerLowDegree.HallCut

#print axioms SumnerLowDegree.GreedyPool.reserve_with_predecessors
#print axioms SumnerLowDegree.HallCut.embeds_of_core_with_predecessors
#print axioms SumnerLowDegree.HallCut.embeds_of_predecessor_coverage
