import Repeated
import ElSahili
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient core_isTree from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Repeated

/-- The outer H2 has an initial embedding of the actual induced core in every
eligible host, independently of its semidegrees. The external 3m−3 theorem
is the merged El Sahili proof (Sky, ported by senamakel). -/
theorem initial_outer_H2 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hw : Fintype.card W=n) (tree : IsOrientedTree D) (hv : Fintype.card V=2*n-2)
    (t : G.IsTournament) (cap : n+4≤3*(leaves D).card) (hc : 2≤n-(leaves D).card) :
    ∃ f : ↥(core D) → V, Function.Injective f ∧
      ∀ x y : ↥(core D), D.Adj x.val y.val → G.Adj (f x) (f y) := by
  classical
  obtain ⟨T,ht,ho⟩ := tree
  have ce (v : W) : v∈core D ↔ T.degree v≠1 := by
    have eq : T.neighborFinset v=univ.filter (fun x => D.Adj v x ∨ D.Adj x v) := by
      ext w; simp only [mem_neighborFinset,mem_filter,mem_univ,true_and]
      exact ⟨adj_or_rev_orient ho,fun h => h.elim (ho.1 _ _) (fun a => (ho.1 _ _ a).symm)⟩
    simp [core,←eq,card_neighborFinset_eq_degree]
  have part : (leaves D).card+(core D).card=n := by
    simpa [leaves,core,hw] using card_filter_add_card_filter_not (s:=univ)
      (p:=fun v : W => (univ.filter fun w => D.Adj v w ∨ D.Adj w v).card=1)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0<(core D).card by omega)
  have tc := core_isTree T ht (show Nonempty {v : W | T.degree v≠1} from ⟨⟨r,(ce _).mp hr⟩⟩)
  have same : (↑(core D) : Set W)={v : W | T.degree v≠1} := Set.ext ce
  rw [←same] at tc
  let C : Digraph ↥(core D) := ⟨fun x y => D.Adj x.val y.val⟩
  let _ : DecidableRel C.Adj := fun x y => inferInstanceAs (Decidable (D.Adj x.val y.val))
  have orient : C.IsOrientation (T.induce ↑(core D)) :=
    ⟨fun _ _ e => ho.1 _ _ e,fun _ _ e => ho.2 _ _ e⟩
  obtain ⟨f,inj⟩ := OMAPort_Sumner.SumnerFC.q31 C tc orient (by rw [Fintype.card_coe]; omega)
    G (by rw [Fintype.card_coe,hv]; omega) t
  exact ⟨f,inj,fun _ _ e => f.map_adj' e⟩
end Sumner.Repeated
