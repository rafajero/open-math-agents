import Side8
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.Branches
open Triple Degrees
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}


open Mixed FanResidual
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)

def Fits (D : Digraph W) (o : W) (k : ℕ) (A B C : Finset W) : Prop :=
  k-2+B.card ≤ A.card+2*C.card+4 ∨
    (k-2+B.card ≤ A.card+2*C.card+6 ∧ C.Nonempty ∧
     ∀ i ∈ B, ∀ j ∈ B, D.Adj o i → D.Adj o j → i=j)

theorem sideCombined {n k : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o : W} {A B C : Finset W} (plan : Plan D o A B C)
    (small : HasSmallPieces D A k)
    (rest : HasSmallPieces D C B.card) (ka : k ≤ A.card)
    (cap : Fits D o k A B C)
    [DecidableRel G.Adj] (U : Finset V) (big : 2*(B ∪ C).card ≤ U.card)
    (good : ∀ p ∈ U, A.card+(k-2) ≤ (inc G.Adj univ p).card) : Embeds D G := by
  rcases cap with h|⟨h,hc,one⟩
  · exact sidePlus ih pat tree host tour plan small rest ka h U big good
  exact sideEight ih pat tree host tour plan small rest ka h hc one U big good
#print axioms sideCombined

set_option maxHeartbeats 1300000 in
theorem mixedEight {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o : W} {E F B C : Finset W}
    (outPlan : Plan D o (E ∪ F) B C)
    (inPlan : Plan (⟨fun x y => D.Adj y x⟩ : Digraph W) o (B ∪ C) E F)
    (ins : HasSmallPieces D (E ∪ F) E.card)
    (outs : HasSmallPieces D (B ∪ C) B.card)
    (budgetOut : Fits D o E.card (E ∪ F) B C)
    (budgetIn : Fits (⟨fun x y => D.Adj y x⟩ : Digraph W) o B.card (B ∪ C) E F) : Embeds D G := by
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
  · exact sideCombined ih pat tree host tour outPlan ins
      (fun S sc => outs S (sc.trans subset_union_right)) a budgetOut U big
      (fun p hp => (mem_filter.mp hp).2)
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  obtain ⟨T,ht,ho⟩ := tree
  have rev : IsOrientedTree Dr :=
    ⟨T,ht,⟨fun u v h => (ho.1 v u h).symm,fun u v h => ho.2 v u h.symm⟩⟩
  have gt : Gr.IsTournament := ⟨tour.1,fun x y ne => tour.2 y x (Ne.symm ne)⟩
  have used := card_sdiff_add_card_eq_card (subset_univ U)
  apply embeds_rev
  apply sideCombined ih pat rev host gt inPlan (flipPieces outs)
    (fun S sf => flipPieces ins S (sf.trans subset_union_right)) b budgetIn (univ \ U) (by omega)
  intro p hp
  have no : (inc G.Adj univ p).card < (E ∪ F).card+(E.card-2) :=
    lt_of_not_ge fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have e : inc Gr.Adj univ p = out G.Adj univ p := by ext x; simp [inc,out,Gr]
  rw [e]
  have := Degrees.split G.Adj tour (mem_univ p)
  omega

theorem balancedEight {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o : W} {E F B C : Finset W}
    (outPlan : Plan D o (E ∪ F) B C)
    (inPlan : Plan (⟨fun x y => D.Adj y x⟩ : Digraph W) o (B ∪ C) E F)
    (ins : HasSmallPieces D (E ∪ F) E.card)
    (outs : HasSmallPieces D (B ∪ C) B.card)
    (elo : 2 ≤ E.card) (blo : 2 ≤ B.card)
    (oneB : ∀ i ∈ B, ∀ j ∈ B, D.Adj o i → D.Adj o j → i=j)
    (oneE : ∀ i ∈ E, ∀ j ∈ E, D.Adj i o → D.Adj j o → i=j)
    (boundB : B.card ≤ F.card+2*C.card+6+min 1 C.card*2)
    (boundE : E.card ≤ C.card+2*F.card+6+min 1 F.card*2) : Embeds D G := by
  have ef := card_union_of_disjoint (disjoint_union_left.mp inPlan.ac).2
  have bc := card_union_of_disjoint (disjoint_union_left.mp outPlan.ac).2
  apply mixedEight ih pat tree host tour outPlan inPlan ins outs
  · by_cases k : C.card=0
    · exact Or.inl (by omega)
    exact Or.inr ⟨by omega,card_pos.mp (by omega),oneB⟩
  by_cases k : F.card=0
  · exact Or.inl (by omega)
  exact Or.inr ⟨by omega,card_pos.mp (by omega),oneE⟩

#print axioms mixedEight
#print axioms balancedEight
end SumnerLowDegree.Branches
