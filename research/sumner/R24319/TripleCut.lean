import CenterCut
import Mixed8
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Leaves
open Mixed Branches FanResidual
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

set_option maxHeartbeats 3500000 in
theorem tripleCut {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (ord : C.card ≤ B.card)
    (left : B.card ≤ 2*C.card+8 ∨ ∃ r, Cut D o (insert o (A ∪ C)) r ∧ B.card ≤ 2*C.card+8+2*r)
    (right : A.card ≤ C.card+6 ∨ ∃ r, Cut (⟨fun x y => D.Adj y x⟩ : Digraph W)
      o (insert o (B ∪ C)) r ∧ A.card ≤ C.card+8+2*r) : Embeds D G := by
  classical
  obtain ⟨pl,only⟩ := layoutPlan plan
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  have off : o ∉ A ∪ B ∪ C := by rw [plan.part]; simp
  simp only [mem_union,not_or] at off
  have bc := (disjoint_union_left.mp plan.ac).2
  have sum := card_union_of_disjoint bc
  have rev : Plan Dr o (B ∪ C) A ∅ := by
    refine ⟨by rw [union_empty,union_comm,← union_assoc,plan.part],
      disjoint_union_left.mpr ⟨plan.ab.symm,(disjoint_union_left.mp plan.ac).1.symm⟩,
      disjoint_empty_right _,⟨v,mem_union_left _ plan.mid⟩,⟨u,plan.left,plan.enter⟩,?_⟩
    intro i j e
    rcases plan.arcs j i e with h|h|h|h|h|h
    · exact Or.inr (Or.inl ⟨h.2,h.1.symm ▸ plan.left⟩)
    · exact Or.inl ⟨mem_union_left _ (h.2.symm ▸ plan.mid),h.1⟩
    · exact Or.inl ⟨mem_union_right _ (h.2.symm ▸ plan.right),h.1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mem_union_left _ h.2,mem_union_left _ h.1⟩)))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mem_union_right _ h.2,mem_union_right _ h.1⟩)))
  have unique (i : W) (e : D.Adj i o) : i=u := by
    rcases plan.arcs i o e with h|h|h|h|h|h
    · exact h.1
    · exact (off.1.2 (h.2.symm ▸ plan.mid)).elim
    · exact (off.2 (h.2.symm ▸ plan.right)).elim
    · exact (off.1.1 h.2).elim
    · exact (off.1.2 h.2).elim
    exact (off.2 h.2).elim
  have small : HasSmallPieces D (B ∪ C) B.card := by
    intro J js jn
    by_cases sub : J ⊆ C
    · exact ⟨J,Subset.rfl,jn,(card_le_card sub).trans ord,fun _ _ _ h =>
        ((mem_sdiff.mp h).2 (mem_sdiff.mp h).1).elim⟩
    obtain ⟨x,hx,xc⟩ := Set.not_subset.mp sub
    refine ⟨J ∩ B,inter_subset_left,⟨x,mem_inter.mpr ⟨hx,(mem_union.mp (js hx)).resolve_right xc⟩⟩,
      card_le_card inter_subset_right,?_⟩
    intro i hi j hj
    have ib := (mem_inter.mp hi).2
    obtain ⟨jj,nj⟩ := mem_sdiff.mp hj
    have jb : j ∉ B := fun h => nj (mem_inter.mpr ⟨jj,h⟩)
    have jc := (mem_union.mp (js jj)).resolve_left jb
    have io : i ≠ o := fun e => off.1.2 (e ▸ ib)
    have jo : j ≠ o := fun e => off.2 (e ▸ jc)
    have ia := disjoint_right.mp plan.ab ib
    have ic := disjoint_left.mp bc ib
    constructor
    · intro e
      rcases plan.arcs i j e with h|h|h|h|h|h <;> tauto
    intro e
    rcases plan.arcs j i e with h|h|h|h|h|h <;> tauto
  have ins : HasSmallPieces D A A.card := by
    intro J js jn
    exact ⟨J,Subset.rfl,jn,card_le_card js,fun _ _ _ h => ((mem_sdiff.mp h).2 (mem_sdiff.mp h).1).elim⟩
  have outP : Plan D o (A ∪ ∅) B C := by rw [union_empty];exact pl
  apply mixedCut ih pat tree host tour outP rev (by rw [union_empty];exact ins) small
  · rw [union_empty]
    have one : ∀ i ∈ B, ∀ j ∈ B, D.Adj o i → D.Adj o j → i=j :=
      fun i hi j hj a b => (only i hi a).trans (only j hj b).symm
    rcases left with h|⟨r,cut,h⟩
    · exact Or.inl (Or.inr ⟨by omega,⟨w,plan.right⟩,one⟩)
    exact Or.inr ⟨r,by omega,cut,one⟩
  rcases right with h|⟨r,cut,h⟩
  · exact Or.inl (Or.inl (by simp only [card_empty];omega))
  refine Or.inr ⟨r,by simp only [card_empty];omega,?_,fun i _ j _ a b => (unique i a).trans (unique j b).symm⟩
  rw [union_empty]
  exact cut
#print axioms tripleCut
end SumnerLowDegree.Leaves
