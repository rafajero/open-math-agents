import BinaryBranchRepair
import ClonedAttachment

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.BinaryLeafAttachment
open Degrees HallCut

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {L : Finset W} {n : ℕ} {p u : ↥(Lᶜ)} {v : V} {B C : Finset W}

/-- A binary source can be repaired at a pivot of outdegree four when its
larger component has a leaf for its attachment root. The root may have an
incoming or outgoing arc within that component. -/
theorem embeds_of_leaf_attachment (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (incoming : ∃ r : ↥(Lᶜ), D.Adj r.val p.val)
    (four : #(out G.Adj univ v) = 4) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val)
    (partition : B ∪ C = (Lᶜ).erase u.val) (disjoint : Disjoint B C)
    (separate : ∀ a ∈ B, ∀ d ∈ C, ¬ D.Adj a d ∧ ¬ D.Adj d a)
    (sizeB : 2 ≤ B.card) (y : B) (z a : C)
    (children : ∀ x : ↥(Lᶜ), D.Adj u.val x.val ↔ x.val = y.val ∨ x.val = z.val)
    (room : B.card ≤ C.card)
    (edge : D.Adj z.val a.val ∨ D.Adj a.val z.val)
    (leaf : ∀ d : C, D.Adj z.val d.val ∨ D.Adj d.val z.val → d = a) : Embeds D G := by
  classical
  have spare : u.val ∉ C := fun hu =>
    (mem_erase.mp (partition ▸ mem_union_right B hu)).1 rfl
  have coreSize : (Lᶜ).card = n-2 := by rw [card_compl,pat,two]
  have cutSize : B.card + C.card = n-3 := by
    rw [← card_union_of_disjoint disjoint,partition,card_erase_of_mem u.property,coreSize]
    omega
  have sizeI := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host,four] at sizeI
  obtain ⟨g,gi,ordinary,w,wv,fresh,zw,forward,backward⟩ :=
    ClonedAttachment.exists_ordinary_clone ih tree tour u.val spare z a edge leaf v
      (by omega) (by omega)
  exact BinaryBranchRepair.embeds_of_ordinary_clone hn ih pat tree host tour two P siblings incoming
    four source partition disjoint separate sizeB y z children room g gi ordinary w wv fresh zw
    (fun d => ⟨forward d,backward d⟩)

#print axioms embeds_of_leaf_attachment

end SumnerLowDegree.BinaryLeafAttachment
