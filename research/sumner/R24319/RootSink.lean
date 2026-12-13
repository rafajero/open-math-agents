import TripleCut
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Leaves
open Mixed Branches
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

theorem rootCut {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (sink : ∀ i ∈ C, ¬ D.Adj w i) :
    Cut D o (insert o (A ∪ C)) (C.card-1) := by
  have off : o ∉ A ∪ B ∪ C := by rw [plan.part];simp
  simp only [mem_union,not_or] at off
  have ac := (disjoint_union_left.mp plan.ac).1
  have bc := (disjoint_union_left.mp plan.ac).2
  have cl : C ⊆ insert o (A ∪ C) := subset_union_right.trans (subset_insert _ _)
  have wo : w ≠ o := fun e => off.2 (e ▸ plan.right)
  have st (j : W) (_ : j ∈ insert o (A ∪ C)) (h : D.Adj w j) : False := by
    rcases plan.arcs w j h with a|a|a|a|a|a
    · exact disjoint_left.mp ac (a.1.symm ▸ plan.left) plan.right
    · exact wo a.1
    · exact wo a.1
    · exact disjoint_left.mp ac a.1 plan.right
    · exact disjoint_left.mp bc a.1 plan.right
    exact sink j a.2 h
  refine ⟨w,cl plan.right,wo,st,C.erase w,(erase_subset _ _).trans cl,card_erase_of_mem plan.right,
    fun e => off.2 (mem_erase.mp e).2,notMem_erase _ _,?_⟩
  intro i hi j hj arc jw
  have iw : i ≠ w := fun e => st j hj (e ▸ arc)
  simp only [mem_erase,iw,jw,ne_eq,not_false_eq_true,true_and]
  rcases plan.arcs i j arc with h|h|h|h|h|h
  · exact iff_of_false (disjoint_left.mp ac (h.1.symm ▸ plan.left)) (h.2.symm ▸ off.2)
  · exact iff_of_false (h.1.symm ▸ off.2) (disjoint_left.mp bc (h.2.symm ▸ plan.mid))
  · exact (jw h.2).elim
  · exact iff_of_false (disjoint_left.mp ac h.1) (disjoint_left.mp ac h.2)
  · exact iff_of_false (disjoint_left.mp bc h.1) (disjoint_left.mp bc h.2)
  exact iff_of_true h.1 h.2
#print axioms rootCut

theorem four {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (ord : C.card ≤ B.card)
    (sink : ∀ i ∈ C, ¬ D.Adj w i)
    (left : B.card ≤ 4*C.card+6) (right : A.card ≤ C.card+6) : Embeds D G :=
  tripleCut ih pat tree host tour plan ha hb ord (Or.inr ⟨_,rootCut plan sink,by omega⟩) (Or.inl right)
#print axioms four
end SumnerLowDegree.Leaves
