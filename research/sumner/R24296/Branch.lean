import Cut
import HallCutTreeLeaves
open Finset SimpleGraph SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Front
variable {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W}
  {D : Digraph W} [DecidableRel D.Adj] {x y z : W}

noncomputable def side (T : SimpleGraph W) (x y : W) : Finset W := by
  classical
  exact univ.filter ((T.deleteEdges {s(x,y)}).Reachable x)

omit [DecidableEq W] in
theorem mem_side (u : W) : u ∈ side T x y ↔ (T.deleteEdges {s(x,y)}).Reachable x u := by
  classical
  simp [side]

omit [DecidableEq W] in
theorem far (tree : T.IsTree) (xy : T.Adj x y) : y ∉ side T x y := by
  rw [mem_side]
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic xy)

theorem edge_exit (tree : T.IsTree) (xy : T.Adj x y) {a b : W}
    (aA : a ∈ side T x y) (bA : b ∉ side T x y) (ab : T.Adj a b) :
    a = x ∧ b = y := by
  have eq : s(a,b) = s(x,y) := by
    by_contra ne
    exact bA ((mem_side _).mpr (((mem_side _).mp aA).trans
      (deleteEdges_adj.mpr ⟨ab,ne⟩).reachable))
  exact (Sym2.eq_iff.mp eq).resolve_right (fun h => far tree xy (h.1 ▸ aA))

theorem sides_disjoint (tree : T.IsTree) (xy : T.Adj x y) (zy : T.Adj z y) (xz : x ≠ z) :
    Disjoint (side T x y) (side T z y) := by
  have no : x ∉ side T z y := fun hx => xz (edge_exit tree zy hx (far tree zy) xy).1
  let H := T.deleteEdges {s(x,y)}
  have walk {a b : W} (w : H.Walk a b) (ha : a ∈ side T x y) (out : a ∉ side T z y) :
      b ∉ side T z y := by
    induction w with
    | nil => exact out
    | @cons a b c ab w ih =>
      have hb := (mem_side (T:=T) (x:=x) (y:=y) b).mpr
        (((mem_side _).mp ha).trans ab.reachable)
      apply ih hb
      intro bz
      have ay := (edge_exit tree zy bz out (deleteEdges_adj.mp ab).1.symm).2
      exact far tree xy (ay ▸ ha)
  apply Finset.disjoint_left.mpr
  intro a ha
  obtain ⟨w⟩ := (mem_side _).mp ha
  exact walk w ((mem_side _).mpr .rfl) no

theorem side_leaf (tree : T.IsTree) (xy : T.Adj x y) :
    ∃ l ∈ side T x y, ∃! a, T.Adj l a := by
  classical
  let H := T.deleteEdges {s(x,y)}
  let C := H.connectedComponentMk x
  have own : x ∈ side T x y := (mem_side _).mpr .rfl
  have eq (t : W) : t ∈ C.supp ↔ t ∈ side T x y := by
    rw [C.mem_supp_iff,mem_side]
    exact ⟨fun e => ConnectedComponent.exact e.symm,fun e => (ConnectedComponent.sound e).symm⟩
  let X : C := ⟨x,(eq x).mpr own⟩
  by_cases ex : ∃ t ∈ side T x y, t ≠ x
  · obtain ⟨t,ht,nt⟩ := ex
    let inst : Nontrivial C := ⟨⟨⟨t,(eq t).mpr ht⟩,X,fun e => nt (congrArg Subtype.val e)⟩⟩
    have tr := (tree.isAcyclic.anti (deleteEdges_le {s(x,y)})).isTree_connectedComponent C
    obtain ⟨u,v,ne,hu,hv⟩ := tr.exists_ne_and_degree_eq_one
    obtain ⟨l,nl,hl⟩ : ∃ l : C, l ≠ X ∧ C.toSimpleGraph.degree l = 1 := by
      by_cases h : u = X
      · exact ⟨v,fun e => ne (h.trans e.symm),hv⟩
      · exact ⟨u,h,hu⟩
    have lA := (eq l.val).mp l.property
    obtain ⟨a,la,unique⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    refine ⟨l.val,lA,a.val,(deleteEdges_adj.mp (show H.Adj l.val a.val from la)).1,?_⟩
    intro b lb
    have ba : b ∈ side T x y := by
      by_contra h
      exact nl (Subtype.ext (edge_exit tree xy lA h lb).1)
    have keep : H.Adj l.val b := by
      apply deleteEdges_adj.mpr
      refine ⟨lb,?_⟩
      intro e
      rcases Sym2.eq_iff.mp (show s(l.val,b) = s(x,y) from e) with e|e
      · exact nl (Subtype.ext e.1)
      · exact far tree xy (e.1 ▸ lA)
    exact congrArg (fun q : C => q.val) (unique ⟨b,(eq b).mpr ba⟩ keep)
  · refine ⟨x,own,y,xy,fun a ha => ?_⟩
    exact (edge_exit tree xy own (fun h => ex ⟨a,h,ha.ne.symm⟩) ha).2

#print axioms mem_side
#print axioms far
#print axioms edge_exit
#print axioms sides_disjoint
#print axioms side_leaf
end SumnerLowDegree.Front
