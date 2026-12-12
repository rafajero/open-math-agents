import Side
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.Branches
open Triple Degrees
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}


open Mixed FanResidual
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)

omit [Fintype W] in
theorem flipPieces {A : Finset W} {k : ℕ} (h : HasSmallPieces D A k) :
    HasSmallPieces (⟨fun x y => D.Adj y x⟩ : Digraph W) A k := by
  intro S sub pos
  obtain ⟨B,bs,bp,bm,bc⟩ := h S sub pos
  exact ⟨B,bs,bp,bm,fun i hi j hj => (bc i hi j hj).symm⟩

set_option maxHeartbeats 1300000 in
theorem mixedCenter {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o : W} {E F B C : Finset W}
    (outPlan : Plan D o (E ∪ F) B C)
    (inPlan : Plan (⟨fun x y => D.Adj y x⟩ : Digraph W) o (B ∪ C) E F)
    (ins : HasSmallPieces D (E ∪ F) E.card)
    (outs : HasSmallPieces D (B ∪ C) B.card)
    (budget : E.card-2+(B.card-2)+max E.card B.card ≤ n) : Embeds D G := by
  classical
  have a : E.card ≤ (E ∪ F).card := card_le_card subset_union_left
  have b : B.card ≤ (B ∪ C).card := card_le_card subset_union_left
  have sz : (E ∪ F).card+(B ∪ C).card=n-1 := by
    rw [card_union_of_disjoint (disjoint_union_left.mp outPlan.ac).2,← Nat.add_assoc,
        ← card_union_of_disjoint outPlan.ab,← card_union_of_disjoint outPlan.ac,
        outPlan.part,card_erase_of_mem (mem_univ _),card_univ,pat]
  have hu : (univ : Finset V).card=2*n-2 := by rw [card_univ,host]
  have pos := card_pos.mpr outPlan.pos
  have pos' := card_pos.mpr inPlan.pos
  let U := univ.filter fun p => (E ∪ F).card+(E.card-2) ≤ (inc G.Adj univ p).card
  by_cases big : 2*(B ∪ C).card ≤ U.card
  · exact side ih pat tree host tour outPlan ins outs
      (fun S sc => outs S (sc.trans subset_union_right)) a (by omega) U big
      (fun p hp => (mem_filter.mp hp).2)
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  obtain ⟨T,ht,ho⟩ := tree
  have rev : IsOrientedTree Dr :=
    ⟨T,ht,⟨fun u v h => (ho.1 v u h).symm,fun u v h => ho.2 v u h.symm⟩⟩
  have gt : Gr.IsTournament := ⟨tour.1,fun x y ne => tour.2 y x (Ne.symm ne)⟩
  have used := card_sdiff_add_card_eq_card (subset_univ U)
  apply embeds_rev
  apply side ih pat rev host gt inPlan (flipPieces outs) (flipPieces ins)
    (fun S sf => flipPieces ins S (sf.trans subset_union_right)) b (by omega) (univ \ U) (by omega)
  intro p hp
  have no : (inc G.Adj univ p).card < (E ∪ F).card+(E.card-2) :=
    lt_of_not_ge fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have e : inc Gr.Adj univ p = out G.Adj univ p := by ext x; simp [inc,out,Gr]
  rw [e]
  have := Degrees.split G.Adj tour (mem_univ p)
  omega

theorem thirds {k l n : ℕ} (hn : 1 ≤ n) (h : 3*max k l ≤ n+4) :
    k-2+(l-2)+max k l ≤ n := by omega

#print axioms flipPieces
#print axioms mixedCenter
#print axioms thirds
end SumnerLowDegree.Branches
