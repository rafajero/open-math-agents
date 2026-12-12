import Merge

open Finset SimpleGraph SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.Front
open Degrees HallCut

variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
  {T : SimpleGraph W} {x r : W} {n : ℕ}

omit [DecidableRel D.Adj] in
/-- A side whose cut edge points outward has at most as many outgoing arcs
(counted by tail, including the cut arc) as vertices. If every vertex has an exit,
each vertex therefore has exactly one. -/
theorem side_unique_exit (tr : T.IsTree) (ori : D.IsOrientation T) (xr : D.Adj x r)
    (nonterminal : ∀ u ∈ side T x r, ∃ v, D.Adj u v) :
    ∀ u ∈ side T x r, ∃! v, D.Adj u v := by
  classical
  let H := T.deleteEdges {s(x,r)}
  let C := H.connectedComponentMk x
  have in_side (u : W) : u ∈ C.supp ↔ u ∈ side T x r := by
    rw [C.mem_supp_iff, mem_side]
    exact ⟨fun eq => ConnectedComponent.exact eq.symm,
      fun h => (ConnectedComponent.sound h).symm⟩
  let : Fintype C := Fintype.ofFinite C
  let : Fintype C.toSimpleGraph.edgeSet := Fintype.ofFinite _
  have ct := (tr.isAcyclic.anti (deleteEdges_le {s(x,r)})).isTree_connectedComponent C
  have edge := ori.1 x r xr
  have r_out := far tr edge
  let Arc := {p : C × W // D.Adj p.1.val p.2}
  let : Fintype Arc := Fintype.ofFinite Arc
  have inner (a : Arc) (h : a.val.2 ∈ side T x r) :
      C.toSimpleGraph.Adj a.val.1 ⟨a.val.2, (in_side _).mpr h⟩ := by
    apply deleteEdges_adj.mpr
    refine ⟨ori.1 _ _ a.property, ?_⟩
    intro e
    rcases Sym2.eq_iff.mp (show s(a.val.1.val,a.val.2) = s(x,r) from e) with eq | eq
    · exact r_out (eq.2 ▸ h)
    · exact r_out (eq.1 ▸ (in_side _).mp a.val.1.property)
  -- The only outgoing arc without an edge in the component is x → r.
  let encode (a : Arc) : Option C.toSimpleGraph.edgeSet :=
    if h : a.val.2 ∈ side T x r then
      some ⟨s(a.val.1, ⟨a.val.2, (in_side _).mpr h⟩), inner a h⟩
    else none
  have inj : Function.Injective encode := by
    intro a b eq
    by_cases ha : a.val.2 ∈ side T x r <;> by_cases hb : b.val.2 ∈ side T x r
    · simp only [encode, dif_pos ha, dif_pos hb] at eq
      have ep := congrArg Subtype.val (Option.some.inj eq)
      rcases Sym2.eq_iff.mp ep with ee | ee
      · exact Subtype.ext (Prod.ext ee.1 (congrArg Subtype.val ee.2))
      · have fst : a.val.1.val = b.val.2 := congrArg Subtype.val ee.1
        have snd : a.val.2 = b.val.1.val := congrArg Subtype.val ee.2
        exact ((ori.2 _ _ (ori.1 _ _ a.property)).mp a.property
          (by rw [fst, snd]; exact b.property)).elim
    · simp [encode, ha, hb] at eq
    · simp [encode, ha, hb] at eq
    · obtain ⟨ax, ar⟩ := edge_exit tr edge ((in_side _).mp a.val.1.property) ha
        (ori.1 _ _ a.property)
      obtain ⟨bx, br⟩ := edge_exit tr edge ((in_side _).mp b.val.1.property) hb
        (ori.1 _ _ b.property)
      exact Subtype.ext (Prod.ext (Subtype.ext (ax.trans bx.symm)) (ar.trans br.symm))
  have card_arc : Fintype.card Arc ≤ Fintype.card C := by
    have bound := Fintype.card_le_of_injective encode inj
    rwa [Fintype.card_option, card_edgeSet, ct.card_edgeFinset] at bound
  let tail (a : Arc) : C := a.val.1
  have onto : Function.Surjective tail := by
    intro u
    obtain ⟨v, uv⟩ := nonterminal u.val ((in_side _).mp u.property)
    exact ⟨⟨(u,v),uv⟩,rfl⟩
  let pick := Function.surjInv onto
  have right : Function.RightInverse pick tail := Function.rightInverse_surjInv onto
  have pick_onto : Function.Surjective pick := by
    by_contra no
    exact (not_lt_of_ge card_arc)
      (Fintype.card_lt_of_injective_not_surjective pick right.injective no)
  have tail_inj : Function.Injective tail := (right.leftInverse_of_surjective pick_onto).injective
  intro u hu
  obtain ⟨v, uv⟩ := nonterminal u hu
  refine ⟨v, uv, fun w uw => ?_⟩
  let a : Arc := ⟨(⟨u,(in_side _).mpr hu⟩,w),uw⟩
  let b : Arc := ⟨(⟨u,(in_side _).mpr hu⟩,v),uv⟩
  exact congrArg (fun p : Arc => p.val.2) (tail_inj (show tail a = tail b from rfl))

omit [DecidableRel D.Adj] in
/-- A branch with no sink has one exit at every vertex and all its vertices
reach the root along directed edges. -/
theorem side_reaches_root (tr : T.IsTree) (ori : D.IsOrientation T) (xr : D.Adj x r)
    (nonterminal : ∀ u ∈ side T x r, ∃ v, D.Adj u v) :
    ∀ u ∈ side T x r, Relation.ReflTransGen D.Adj u r := by
  have unique := side_unique_exit tr ori xr nonterminal
  let H := T.deleteEdges {s(x,r)}
  have walk {a b : W} (p : H.Walk a b) (ha : a ∈ side T x r)
      (reach : Relation.ReflTransGen D.Adj a r) :
      Relation.ReflTransGen D.Adj b r := by
    induction p with
    | nil => exact reach
    | @cons a b c ab _ ih =>
      have hb : b ∈ side T x r := (mem_side b).mpr (((mem_side a).mp ha).trans ab.reachable)
      apply ih hb
      have abT := (deleteEdges_adj.mp ab).1
      by_cases h : D.Adj b a
      · exact reach.head h
      have abD := (ori.2 _ _ abT).mpr h
      rcases reach.cases_head with eq | ⟨v,av,vr⟩
      · exact (far tr (ori.1 _ _ xr) (eq ▸ ha)).elim
      · obtain ⟨w, _, uniq⟩ := unique a ha
        exact ((uniq v av).trans (uniq b abD).symm) ▸ vr
  intro u hu
  obtain ⟨p⟩ := (mem_side u).mp hu
  exact walk p ((mem_side x).mpr .rfl) (.single xr)

/-- With no internal sinks, each incoming side either contains a sink leaf
or is oriented toward the root, with exactly one exit at each vertex. -/
theorem side_classification (tr : T.IsTree) (ori : D.IsOrientation T)
    (xr : D.Adj x r) (sink_leaf : ∀ l, (∀ w, ¬ D.Adj l w) → l ∈ treeLeaves D) :
    (∃ l ∈ side T x r, l ∈ treeLeaves D ∧ ∀ w, ¬ D.Adj l w) ∨
      (∀ u ∈ side T x r, (∃! v, D.Adj u v) ∧ Relation.ReflTransGen D.Adj u r) := by
  classical
  by_cases has_sink : ∃ l ∈ side T x r, l ∈ treeLeaves D ∧ ∀ w, ¬ D.Adj l w
  · exact Or.inl has_sink
  have exits (u : W) (hu : u ∈ side T x r) : ∃ v, D.Adj u v := by
    by_contra! h
    exact has_sink ⟨u,hu,sink_leaf u h,h⟩
  exact Or.inr (fun u hu => ⟨side_unique_exit tr ori xr exits u hu,
    side_reaches_root tr ori xr exits u hu⟩)

/-- In the absence of internal sinks, a vertex with two exits in an incoming
branch forces that branch to contain a sink leaf. -/
theorem sink_leaf_of_branching (tr : T.IsTree) (ori : D.IsOrientation T)
    (xr : D.Adj x r) (sink_leaf : ∀ l, (∀ w, ¬ D.Adj l w) → l ∈ treeLeaves D)
    (branching : ∃ u ∈ side T x r, ∃ a b, a ≠ b ∧ D.Adj u a ∧ D.Adj u b) :
    ∃ l ∈ side T x r, l ∈ treeLeaves D ∧ ∀ w, ¬ D.Adj l w := by
  rcases side_classification tr ori xr sink_leaf with leaf | inward
  · exact leaf
  obtain ⟨u,hu,a,b,ne,ua,ub⟩ := branching
  obtain ⟨v,_,unique⟩ := (inward u hu).1
  exact (ne ((unique a ua).trans (unique b ub).symm)).elim

/-- Two branches with an outgoing fork suffice at a parent of a sink leaf.
The remaining leaves may be mixed. -/
theorem embeds_of_branching_merge (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tr : T.IsTree) (ori : D.IsOrientation T)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (v : V) (degree : #(out G.Adj univ v) ≤ 4)
    (r x z c : W) (xz : x ≠ z) (xr : D.Adj x r) (zr : D.Adj z r)
    (rc : D.Adj r c) (hc : c ∈ treeLeaves D) (cs : ∀ w, ¬ D.Adj c w)
    (left : ∃ u ∈ side T x r, ∃ a b, a ≠ b ∧ D.Adj u a ∧ D.Adj u b)
    (right : ∃ u ∈ side T z r, ∃ a b, a ≠ b ∧ D.Adj u a ∧ D.Adj u b) :
    Embeds D G := by
  by_cases sink_leaf : ∀ l, (∀ w, ¬ D.Adj l w) → l ∈ treeLeaves D
  swap
  · push Not at sink_leaf
    obtain ⟨s,hs,sinternal⟩ := sink_leaf
    exact FourInternal.embeds_of_internal_sink hn ih pat ⟨T,tr,ori⟩ host tour s hs
      (by simpa [treeLeaves, hs] using sinternal) v degree
  obtain ⟨a,aa,aleaf,asink⟩ := sink_leaf_of_branching tr ori xr sink_leaf left
  obtain ⟨b,bb,bleaf,bsink⟩ := sink_leaf_of_branching tr ori zr sink_leaf right
  apply merge_cut hn ih pat tr ori host tour v degree r x z a b c xz xr zr rc aa bb
  intro l hl
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨aleaf,asink⟩
  · exact ⟨bleaf,bsink⟩
  · exact ⟨hc,cs⟩

#print axioms side_unique_exit
#print axioms side_reaches_root
#print axioms side_classification
#print axioms sink_leaf_of_branching
#print axioms embeds_of_branching_merge

end SumnerLowDegree.Front
