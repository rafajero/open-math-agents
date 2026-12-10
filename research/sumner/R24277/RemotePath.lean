import RemoteBranch
import PathReservoir
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.RemoteBranch
open Degrees HallCut
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

theorem embeds_of_directed_source_branch {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (host : Fintype.card V=2*n-2)
    (tour : G.IsTournament) (two : L.card=2) (P : LeafPlan D L) (p : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l=p ∧ P.sink l=true) (v : V) (four : #(out G.Adj univ v)=4)
    (width : ∀ x, G.Adj x v → #(out G.Adj (out G.Adj univ v) x) ≤ 3)
    (u : ↥(Lᶜ)) (t : W) (ut : D.Adj u.val t) (noIn : ∀ w, ¬ D.Adj w u.val)
    (only : ∀ w, D.Adj u.val w → w=t) (C : Finset W) (sub : C ⊆ Lᶜ)
    (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val)
    (index : C ↪ Fin C.card)
    (arcs : ∀ x y : C, D.Adj x.val y.val → (index x).val+1=(index y).val) : Embeds D G := by
  apply embeds_of_inevitable_source_branch hn ih pat tree host tour two P p siblings v four width u t ut noIn only C uc pc cross
  intro R size
  have bound := card_le_card sub
  rw [card_compl, pat, two] at bound
  exact embeds_path_in_pool tour C R (by omega) index arcs

#print axioms embeds_of_directed_source_branch
end SumnerLowDegree.RemoteBranch
