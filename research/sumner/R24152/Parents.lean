import DistinctTriples
import SixConclusion
open SimpleGraph Finset
open private core_isTree unique_neighbor from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round52
theorem twoParents {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (ht : T.IsTree) (hc : 2 ≤ Fintype.card {w // T.degree w ≠ 1})
    (p : {w // T.degree w = 1} → {w // T.degree w ≠ 1})
    (adj : ∀ l, T.Adj l.val (p l).val) : ∃ l r, p l ≠ p r := by
  classical
  let P := ({w : W | T.degree w ≠ 1} : Set W)
  haveI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp hc
  let C := T.induce P
  obtain ⟨x,y,ne,hx,hy⟩ := (core_isTree T ht (inferInstance : Nonempty P)).exists_ne_and_degree_eq_one
  have liftLeaf (v : P) (hv : C.degree v = 1) : ∃ l, p l = v := by
    obtain ⟨z,hz,only⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    by_contra! missing
    apply v.property
    apply degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨z.val,hz,?_⟩
    intro w h
    by_cases leaf : T.degree w = 1
    · let l : {w // T.degree w=1} := ⟨w,leaf⟩
      exact False.elim (missing l (Subtype.ext (unique_neighbor T leaf (adj l) h.symm)))
    · exact congrArg Subtype.val (only (⟨w,leaf⟩ : P) h)
  obtain ⟨l,hl⟩ := liftLeaf x hx
  obtain ⟨r,hr⟩ := liftLeaf y hy
  exact ⟨l,r,hl ▸ hr ▸ ne⟩
end Sumner.Round52
