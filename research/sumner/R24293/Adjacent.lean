import GreedyPool
import PrefixHall
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.HallCut
open Degrees

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj]
  {L : Finset W} {n : ℕ}

/-- It suffices to embed the core in a greedy prefix of length c+h-1.
The core can have vertices that do not support any removed leaf. -/
theorem embeds_of_short_core
    (pat : Fintype.card W = n) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (plan : LeafPlan D L)
    (sink : ∀ l, plan.sink l = true)
    (pos : 0 < L.card) (small : L.card < n)
    (core : ∀ U : Finset V, U.card = n-L.card + (univ.image plan.parent).card - 1 →
      ∃ f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G,
        Function.Injective f ∧ ∀ a, f a ∈ U) :
    Embeds D G := by
  have hle : (univ.image plan.parent).card ≤ L.card :=
    card_image_le.trans (by simp)
  obtain ⟨U,uc,good⟩ := GreedyPool.reserve tour
    (n-L.card + (univ.image plan.parent).card - 1) (by omega)
  obtain ⟨f,hf,hu⟩ := core U uc
  let C := coreImage (fun a => f a)
  have size : C.card = n-L.card := by
    rw [show C = univ.image (fun a => f a) from rfl,
      card_image_of_injective _ hf,card_univ,Fintype.card_coe,card_compl,pat]
  have cu : C ⊆ U := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact hu a
  apply embeds_of_prefix_parent_vertex plan sink f hf
  intro P nonempty sub
  have pc : P ⊆ C := by
    intro x hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image_of_mem _ (mem_univ (plan.parent l))
  obtain ⟨x,hx,bound⟩ := good C cu P pc nonempty
  refine ⟨x,hx,?_⟩
  change 2*(out G.Adj Cᶜ x).card + (univ.image plan.parent).card + 1 ≥ 2*L.card + P.card
  omega

/-- Inductive Sumner step when at most one core vertex lacks a sink leaf.
All orientations of the induced core are allowed. -/
theorem embeds_adjacent_centers
    (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true)
    (pos : 0 < L.card) (small : L.card < n)
    (coverage : n-L.card ≤ (univ.image plan.parent).card+1) :
    Embeds D G := by
  apply embeds_of_short_core pat host tour plan sink pos small
  intro U uc
  have sz : (Lᶜ).card = n - L.card := by rw [card_compl,pat]
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have hp : 0 < (univ.image plan.parent).card :=
    card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ (⟨x,hx⟩ : L))⟩
  obtain ⟨g,gi⟩ := embeds_induced_forest_of_ih ih tree (A := Lᶜ)
    (by omega) (by omega) tour (U := U) (by omega) (by omega)
  exact ⟨⟨fun a => (g a).val,fun h => g.map_adj' h⟩,
    fun _ _ eq => gi (Subtype.ext eq),fun a => (g a).property⟩

#print axioms embeds_of_short_core
#print axioms embeds_adjacent_centers
end SumnerLowDegree.HallCut
