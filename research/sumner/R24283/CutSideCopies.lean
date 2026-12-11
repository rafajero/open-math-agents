import RigidRoot
import Mathlib.Combinatorics.SimpleGraph.Sum

open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

namespace SumnerLowDegree.CutSideCopies
open Degrees

private theorem bridge_tree {X Y : Type} [Fintype X] [Fintype Y]
    {P : SimpleGraph X} {Q : SimpleGraph Y} (p : P.IsTree) (q : Q.IsTree) (x : X) (y : Y) :
    ((P.sum Q) ⊔ SimpleGraph.edge (Sum.inl x) (Sum.inr y)).IsTree := by
  classical
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨p.connected.sum_sup_edge q.connected, ?_⟩
  have left := p.card_edgeFinset
  have right := q.card_edgeFinset
  have sumEq := Fintype.card_congr (P.edgeSetSumEquiv (H := Q))
  rw [Fintype.card_sum] at sumEq
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, ← SimpleGraph.edgeFinset_card]
  have edges := @SimpleGraph.card_edgeFinset_sup_edge _ (P.sum Q) (Sum.inl x) (Sum.inr y) _ _ _ (by simp) (by simp)
  simp only [SimpleGraph.edgeFinset_card] at edges left right ⊢
  omega

private def graft {X Y : Type} (P : Digraph X) (Q : Digraph Y) (x : X) (y : Y)
    (forward : Prop) : Digraph (X ⊕ Y) := ⟨fun a b => match a, b with
    | .inl i, .inl j => P.Adj i j
    | .inr i, .inr j => Q.Adj i j
    | .inl i, .inr j => i = x ∧ j = y ∧ forward
    | .inr j, .inl i => i = x ∧ j = y ∧ ¬forward⟩

private theorem graft_tree {X Y : Type} [Fintype X] [Fintype Y]
    {P : Digraph X} {Q : Digraph Y} (p : IsOrientedTree P) (q : IsOrientedTree Q)
    (x : X) (y : Y) (f : Prop) : IsOrientedTree (graft P Q x y f) := by
  classical
  obtain ⟨A,ta,oa⟩ := p
  obtain ⟨B,tb,ob⟩ := q
  refine ⟨_,bridge_tree ta tb x y,?_,?_⟩
  · rintro (i|i) (j|j) ij
    · exact Or.inl (oa.1 _ _ ij)
    · obtain ⟨rfl,rfl,_⟩ := ij; exact Or.inr (by simp [SimpleGraph.edge_adj])
    · obtain ⟨rfl,rfl,_⟩ := ij; exact Or.inr (by simp [SimpleGraph.edge_adj])
    · exact Or.inl (ob.1 _ _ ij)
  · rintro (i|i) (j|j) ij <;> simp [SimpleGraph.edge_adj] at ij
    · exact oa.2 _ _ ij
    · obtain ⟨rfl,rfl⟩ := ij; simp [graft]
    · obtain ⟨rfl,rfl⟩ := ij; simp [graft]
    · exact ob.2 _ _ ij

private theorem extendPart {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W}
    (tree : IsOrientedTree D) (C : Finset W) [Nonempty C] :
    ∃ E : Digraph C, (∀ a b : C, D.Adj a.val b.val → E.Adj a b) ∧ IsOrientedTree E := by
  classical
  obtain ⟨T,t,o⟩ := tree
  exact exists_orientedTree_of_acyclic (RigidRoot.onSet D C) (t.isAcyclic.induce (C : Set W))
    ⟨fun a b h => o.1 _ _ h, fun a b h => o.2 _ _ h⟩

/-- Duplicate the side `H` of a cut in `C`. Both copies agree outside `H`.
The orientation between the attachment images determines which copy is kept first. -/
theorem ordinary_cut_copies {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {C : Finset W} {n : ℕ} (ih : Induction.SmallerSumner n) (tree : IsOrientedTree D)
    (tour : G.IsTournament) (I : Finset V) (H : Finset W) (sub : H ⊆ C)
    (z : C) (zh : z.val ∈ H) (a : C) (j : H) (_outside : a.val ∉ H)
    (cut : ∀ x : C, ∀ y : H, x.val ∉ H → (D.Adj x.val y.val ∨ D.Adj y.val x.val) → x = a ∧ y = j)
    (lt : C.card + H.card < n) (cap : 2*(C.card+H.card)-2 ≤ I.card) :
    ∃ g k : RigidRoot.onSet D C →g G, Function.Injective g ∧ Function.Injective k ∧
      (∀ d, g d ∈ I) ∧ (∀ d, k d ∈ I) ∧ ∃ S : Finset V, S.card ≤ H.card ∧
      (∀ d, k d = g d ∨ k d ∈ S) ∧ (∀ d, k d ≠ g z) ∧ G.Adj (g z) (k z) := by
  classical
  let : Nonempty C := ⟨a⟩
  let : Nonempty H := ⟨j⟩
  obtain ⟨P,ep,pt⟩ := extendPart tree C
  obtain ⟨Q,eqt,qt⟩ := extendPart tree H
  let E := graft P Q a j (D.Adj a.val j.val)
  have et : IsOrientedTree E := graft_tree pt qt ..
  obtain ⟨J,js,jc⟩ := exists_subset_card_eq cap
  let gj : Digraph J := ⟨fun x y => G.Adj x.val y.val⟩
  have posC := card_pos.mpr (show C.Nonempty from ⟨z.val,z.property⟩)
  have posH := card_pos.mpr (show H.Nonempty from ⟨j.val,j.property⟩)
  obtain ⟨f,fi⟩ := ih (C.card+H.card) (by omega) lt E (by simp) et gj (by simpa using jc)
    (isTournament_induce tour J)
  let img (t : C ⊕ H) : V := (f t).val
  have inj : Function.Injective img := fun _ _ e => fi (Subtype.ext e)
  have mem (t) : img t ∈ I := js (f t).property
  have arc {x y} (h : E.Adj x y) : G.Adj (img x) (img y) := f.map_adj' h
  let switch (d : C) : C ⊕ H := if h : d.val ∈ H then .inr ⟨d.val,h⟩ else .inl d
  have swIn (d : C) (h : d.val ∈ H) : switch d = .inr ⟨d.val,h⟩ := dif_pos h
  have swOut (d : C) (h : d.val ∉ H) : switch d = .inl d := dif_neg h
  have swInj : Function.Injective switch := by
    intro x y h
    have val : ∀ d, Sum.elim (fun i : C => i.val) (fun i : H => i.val) (switch d) = d.val := by
      intro d; by_cases h : d.val ∈ H <;> simp [switch,h]
    exact Subtype.ext ((val x).symm.trans ((congrArg _ h).trans (val y)))
  obtain ⟨T,_,ori⟩ := tree
  have reverse {x y} (h : D.Adj x y) : ¬D.Adj y x := (ori.2 x y (ori.1 x y h)).mp h
  let l : RigidRoot.onSet D C →g G := ⟨fun d => img (.inl d),fun {i j} e => arc (ep i j e : E.Adj (.inl i) (.inl j))⟩
  let r : RigidRoot.onSet D C →g G := ⟨fun d => img (switch d),by
    intro x y xy
    apply arc
    by_cases hx : x.val ∈ H <;> by_cases hy : y.val ∈ H
    · rw [swIn x hx,swIn y hy]; exact eqt _ _ xy
    · rw [swIn x hx,swOut y hy]
      obtain ⟨ha,hj⟩ := cut y ⟨x.val,hx⟩ hy (.inr xy)
      exact ⟨ha,hj,by simpa only [← ha,← hj] using reverse xy⟩
    · rw [swOut x hx,swIn y hy]
      obtain ⟨ha,hj⟩ := cut x ⟨y.val,hy⟩ hx (.inl xy)
      exact ⟨ha,hj,by simpa only [← ha,← hj] using xy⟩
    · rw [swOut x hx,swOut y hy]; exact ep _ _ xy⟩
  have li : Function.Injective l := inj.comp Sum.inl_injective
  have ri : Function.Injective r := inj.comp swInj
  have outsideSame (d : C) (hd : d.val ∉ H) : r d = l d := congrArg img (swOut d hd)
  have otherFree (d : C) : r d ≠ l z := by
    intro h
    have e : switch d = Sum.inl z := inj h
    by_cases hd : d.val ∈ H
    · simp [swIn d hd] at e
    · rw [swOut d hd] at e
      exact hd ((Sum.inl.inj e).symm ▸ zh)
  have firstFree (d : C) : l d ≠ r z := by
    intro h
    have e : Sum.inl d = switch z := inj h
    simp [swIn z zh] at e
  have reserve (g k : RigidRoot.onSet D C →g G)
      (same : ∀ d : C, d.val ∉ H → k d = g d) :
      ∃ S : Finset V, S.card ≤ H.card ∧ ∀ d : C, k d = g d ∨ k d ∈ S := by
    let loc (d : H) : V := k ⟨d.val,sub d.property⟩
    refine ⟨univ.image loc, ?_, ?_⟩
    · simpa using (card_image_le (s := (univ : Finset H)) (f := loc))
    · intro d; by_cases hd : d.val ∈ H
      · exact Or.inr (mem_image_of_mem loc (mem_univ (⟨d.val,hd⟩ : H)))
      · exact Or.inl (same d hd)
  by_cases win : G.Adj (l z) (r z)
  · obtain ⟨S,sz,m⟩ := reserve l r outsideSame
    exact ⟨l,r,li,ri,fun d => mem _,fun d => mem _,S,sz,m,otherFree,win⟩
  · obtain ⟨S,sz,m⟩ := reserve r l (fun d hd => (outsideSame d hd).symm)
    exact ⟨r,l,ri,li,fun d => mem _,fun d => mem _,S,sz,m,firstFree,(tour.2 _ _ (otherFree z)).mpr win⟩

#print axioms bridge_tree
#print axioms graft_tree
#print axioms extendPart
#print axioms ordinary_cut_copies
end SumnerLowDegree.CutSideCopies
