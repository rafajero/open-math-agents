import BinaryBranchRepair
import CutSideCopies

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.CutSideClosure
open Degrees HallCut

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {L : Finset W} {n : ℕ} {p u : ↥(Lᶜ)} {v : V} {B C : Finset W}

/-- A copy of the side of a cut containing the child can be duplicated when
the induction and the reservation budgets both admit its order.  The
attachment vertex on that side may differ from the child itself. -/
theorem embeds_of_small_cut_side (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (incoming : ∃ r : ↥(Lᶜ), D.Adj r.val p.val)
    (four : #(out G.Adj univ v) = 4) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val)
    (partition : B ∪ C = (Lᶜ).erase u.val) (disjoint : Disjoint B C)
    (separate : ∀ a ∈ B, ∀ d ∈ C, ¬ D.Adj a d ∧ ¬ D.Adj d a)
    (sizeB : 2 ≤ B.card) (y : B) (z : C)
    (children : ∀ a : ↥(Lᶜ), D.Adj u.val a.val ↔ a.val = y.val ∨ a.val = z.val)
    (H : Finset W) (sub : H ⊆ C) (zh : z.val ∈ H) (a : C) (j : H)
    (outside : a.val ∉ H)
    (cut : ∀ x : C, ∀ y : H, x.val ∉ H → (D.Adj x.val y.val ∨ D.Adj y.val x.val) →
      x = a ∧ y = j)
    (duplicate : H.card ≤ B.card) (reserve : B.card + H.card ≤ C.card + 1) : Embeds D G := by
  classical
  let I := inc G.Adj univ v
  have coreSize : (Lᶜ).card = n-2 := by rw [card_compl,pat,two]
  have cutSize : B.card + C.card = n-3 := by
    rw [← card_union_of_disjoint disjoint,partition,card_erase_of_mem u.property,coreSize]
    omega
  have sizeI := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host,four] at sizeI
  change 4 + I.card + 1 = 2*n-2 at sizeI
  obtain ⟨g,k,gi,ki,gI,kI,S,sizeS,placed,free,edge⟩ :=
    CutSideCopies.ordinary_cut_copies ih tree tour I H sub z zh a j outside cut
      (by omega) (by omega)
  exact BinaryBranchRepair.embeds_of_ordinary_branch_replacement hn ih pat tree host tour two P
    siblings incoming four source partition disjoint separate sizeB y z children g k gi ki
    (fun d => (mem_filter.mp (gI d)).2) (fun d => (mem_filter.mp (kI d)).2)
    S (by omega) placed free edge

#print axioms embeds_of_small_cut_side

end SumnerLowDegree.CutSideClosure
