import StrongFive
open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
open private adj_or_rev_orient core_isTree leaf_parent_exists from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round53
theorem embeds_five_strong {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (tree : IsOrientedTree D) (host : Fintype.card V=2*n-2)
    (t : G.IsTournament) (hk : (leaves D).card=5) (hn : 10≤n) (cap : n≤11)
    (hs : semi G (n-4)) : Embeds D G := by
  classical
  obtain ⟨T,hT,hO⟩ := tree
  have degree (w : W) : T.degree w = (univ.filter fun z => D.Adj w z ∨ D.Adj z w).card := by
    rw [←SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset,mem_filter,mem_univ,true_and]
    exact ⟨adj_or_rev_orient hO,fun h => h.elim (hO.1 _ _) (fun a => (hO.1 _ _ a).symm)⟩
  have leaf (w : W) : w∈leaves D ↔ T.degree w=1 := by simp [leaves,degree]
  have internal (w : W) : w∈core D ↔ T.degree w≠1 := by simp [core,degree]
  let P := ({w : W | T.degree w ≠ 1} : Set W)
  let L := ({w : W | T.degree w = 1} : Set W)
  have cl : Fintype.card L = (leaves D).card := Fintype.card_of_subtype _ leaf
  have cp : Fintype.card P = (core D).card := Fintype.card_of_subtype _ internal
  have order : Fintype.card P+Fintype.card L=n := by
    rw [cl,cp,Nat.add_comm,←hW,←card_univ]
    exact card_filter_add_card_filter_not (s:=univ) _
  have alive : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  choose parent adj using leaf_parent_exists T hT alive
  have semi0 : semi G (n-5) := fun z => ⟨(by omega : n-5≤n-4).trans (hs z).1,(by omega : n-5≤n-4).trans (hs z).2⟩
  apply embeds_five_copy hW T hT hO host t (by omega) hk semi0 parent adj
  let C : Digraph P := ⟨fun x y => D.Adj x.val y.val⟩
  let _ : DecidableRel C.Adj := fun x y => inferInstanceAs (Decidable (D.Adj x.val y.val))
  let key (l : L) := (parent l, decide (D.Adj (parent l).val l.val))
  have tc : IsOrientedTree C := ⟨T.induce P,core_isTree T hT alive,fun _ _ a => hO.1 _ _ a,fun _ _ a => hO.2 _ _ a⟩
  exact strongFive tc key (by omega) host (by omega) hn cap t hs
end Sumner.Round53
