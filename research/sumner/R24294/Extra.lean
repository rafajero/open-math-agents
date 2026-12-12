import Strict
import ApplyBonus
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.HallCut
open Degrees

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj]
  {L : Finset W} {n : ℕ}

/-- The core may now use c+h positions, one more than in R24293. -/
theorem embeds_of_larger_core
    (pat : Fintype.card W = n) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (plan : LeafPlan D L)
    (sink : ∀ l, plan.sink l = true)
    (parents : 2 ≤ (univ.image plan.parent).card)
    (core : ∀ U : Finset V, U.card = n-L.card + (univ.image plan.parent).card →
      ∃ f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G,
        Function.Injective f ∧ ∀ a, f a ∈ U) :
    Embeds D G := by
  have hle : (univ.image plan.parent).card ≤ L.card :=
    card_image_le.trans (by simp)
  have hcore : (univ.image plan.parent).card ≤ n-L.card := by
    have h := card_le_univ (univ.image plan.parent)
    rwa [Fintype.card_coe,card_compl,pat] at h
  let r := n-L.card + (univ.image plan.parent).card - 1
  have room : r+3 ≤ (univ : Finset V).card := by rw [card_univ]; unfold r; omega
  obtain ⟨b,_⟩ := card_pos.mp (show 0 < (univ : Finset V).card by omega)
  obtain ⟨U,_,uc,a,_,_,cert⟩ := GreedyPool.prefix_strict tour r univ b room
  have size : U.card = n-L.card + (univ.image plan.parent).card := by unfold r at *; omega
  refine embeds_of_prefix_bonus pat host plan sink parents U size ?_ (core U size)
  intro P pu pn Q qu dis cov
  have h := cert P pu pn Q qu dis cov
  rw [card_univ] at h
  by_cases hp : 2 ≤ P.card
  · simpa only [hp,true_or,if_true] using h
  · simp only [hp,if_false]; split at h <;> omega

/-- All but up to two vertices of the retained tree may carry sink
leaves. The orientation of the retained tree is unrestricted. -/
theorem embeds_two_uncovered
    (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true)
    (parents : 2 ≤ (univ.image plan.parent).card)
    (coverage : n-L.card ≤ (univ.image plan.parent).card+2) :
    Embeds D G := by
  apply embeds_of_larger_core pat host tour plan sink parents
  intro U uc
  have sz : (Lᶜ).card = n - L.card := by rw [card_compl,pat]
  have hle : (univ.image plan.parent).card ≤ L.card :=
    card_image_le.trans (by simp)
  have h := card_le_univ (univ.image plan.parent)
  rw [Fintype.card_coe] at h
  obtain ⟨g,gi⟩ := embeds_induced_forest_of_ih ih tree (A := Lᶜ)
    (by omega) (by omega) tour (U := U) (by omega) (by omega)
  exact ⟨⟨fun a => (g a).val,fun arc => g.map_adj' arc⟩,
    fun _ _ eq => gi (Subtype.ext eq),fun a => (g a).property⟩

#print axioms embeds_of_larger_core
#print axioms embeds_two_uncovered
end SumnerLowDegree.HallCut
