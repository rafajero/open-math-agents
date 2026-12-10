import HighTriangle
import SourceSuffices
import HallCutTreeLeaves

open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.HighTriangle
open Degrees HallCut VirtualSource

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

/-- A real core copy living entirely among the pivot's predecessors extends
the siblings at the pivot and a common successor of the pivot and parent. -/
private theorem contradiction_of_ordinary_sibling_copy (tour : G.IsTournament) (two : L.card = 2)
    (P : LeafPlan D L) (p : ↥(Lᶜ)) (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (v q : V) (vq : G.Adj v q) (g : ThreeLeafPin.Copy D L G) (gi : Function.Injective g)
    (inside : ∀ w, G.Adj (g w) v) (pq : G.Adj (g p) q) (bad : ¬ Embeds D G) : False := by
  classical
  let C := coreImage (fun a => g a)
  have vq' : v ≠ q := fun e => tour.1 q (e ▸ vq)
  have vf : v ∉ C := by
    intro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    exact tour.1 v (eq ▸ inside a)
  have qf : q ∉ C := by
    intro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    exact (tour.2 v q vq').mp vq (eq ▸ inside a)
  have sub : ({v,q} : Finset V) ⊆ out G.Adj Cᶜ (g p) :=
    insert_subset (mem_filter.mpr ⟨mem_compl.mpr vf,inside p⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_compl.mpr qf,pq⟩))
  have bound := card_le_card sub
  rw [card_pair vq'] at bound
  have few := ThreeLeafPin.few_free P p siblings g gi bad
  change #(out G.Adj Cᶜ (g p)) < L.card at few
  omega

/-- For siblings, prescribing a source distinct from their parent keeps
that parent ordinary. No retained arc into the parent is needed. -/
theorem sibling_high_child_beats_each_ordinary {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L) (p : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true) (v : V) (four : #(out G.Adj univ v) = 4)
    (u y : ↥(Lᶜ)) (up : u ≠ p) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val) (uy : D.Adj u.val y.val)
    (single : ∀ b : ↥(Lᶜ), D.Adj u.val b.val → b = y)
    (bad : ¬ Embeds D G) (z : V) (zv : G.Adj z v) :
    ∃ f : ThreeLeafPin.Copy D L (virtual G v), Function.Injective f ∧ f u = v ∧ (∀ a, f a ≠ z) ∧
      f y ∈ candidates G v (n + #(out D.Adj Lᶜ y.val)) ∧ G.Adj (f y) z := by
  classical
  obtain ⟨f,fi,uv,zone,miss⟩ := PrescribedCut.copy_at_source hn ih pat tree host tour two v four.le u
    source z (fun e => tour.1 v (by simpa only [e] using zv))
  have fp : f p ≠ v := fun e => up (fi (uv.trans e.symm))
  have ea : f y ≠ v ∧ (f u = v ∨ G.Adj (f u) (f y)) := f.map_adj' uy
  have yv := (zone y).resolve_left ea.1
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < L.card by omega)
  let l : L := ⟨s,hs⟩
  have parent := congrArg Subtype.val (siblings l).1
  have ps : D.Adj p.val s := ((P.arcs l p.val).1).mpr ⟨parent.symm,(siblings l).2⟩
  have leaf : (∀ x, D.Adj x s → x = p.val) ∧ (∀ x, ¬ D.Adj s x) :=
    ⟨fun x xs => ((P.arcs l x).1.mp xs).1.trans parent, (sink_of_plan P l (siblings l).2).2⟩
  obtain ⟨q,vq,pq,_,_⟩ := FilteredFanWitness.common_scored_successor (by omega) ih pat tree host
    tour p.val s ps leaf bad v (f p)
  have rep (c : V) (cy : G.Adj c (f y)) (a b : ↥(Lᶜ)) (av : f a = v) (ab : D.Adj a.val b.val) :
      G.Adj c (f b) := (single b (fi (av.trans uv.symm) ▸ ab)).symm ▸ cy
  have one (k : V) (vk : G.Adj v k) (ky : G.Adj k (f y)) : q = k :=
    sibling_win_eq_replacement tour two P p siblings v f fi zone fp k ⟨vk,rep k ky⟩ bad q vq pq
  have colors : 3 ≤ #(out G.Adj (out G.Adj univ v) (f y)) := by
    have result := ColorCover.three_colors_covered tour v four {f y}
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,yv⟩)) (fun c d vc vd hc hd =>
        (one c vc (hc _ (mem_singleton_self _))).symm.trans (one d vd (hd _ (mem_singleton_self _))))
    simpa using result
  have free (x : V) (xv : G.Adj x v) (fresh : x ∉ coreImage (fun a => f a)) : G.Adj (f y) x := by
    have notX (a : ↥(Lᶜ)) : f a ≠ x := fun e => fresh (e ▸ mem_image_of_mem (fun t => f t) (mem_univ a))
    apply (tour.2 _ _ (notX y)).mpr
    intro xy
    let g : ThreeLeafPin.Copy D L G := ⟨fun a => replace v x (f a),by
      intro a b ab
      have e : f b ≠ v ∧ (f a = v ∨ G.Adj (f a) (f b)) := f.map_adj' ab
      by_cases av : f a = v
      · simpa [replace,av,e.1] using rep x xy a b av ab
      · simpa [replace,av,e.1] using e.2.resolve_left av⟩
    have gi : Function.Injective g := by
      intro a b e
      change replace v x (f a) = replace v x (f b) at e
      by_cases av : f a = v <;> by_cases bv : f b = v <;> simp only [replace,av,bv,if_true,if_false] at e
      · exact fi (av.trans bv.symm)
      · exact (notX b e.symm).elim
      · exact (notX a e).elim
      · exact fi e
    have inside (a : ↥(Lᶜ)) : G.Adj (g a) v := by
      change G.Adj (replace v x (f a)) v
      by_cases av : f a = v
      · simpa [replace,av] using xv
      · simpa [replace,av] using (zone a).resolve_left av
    exact contradiction_of_ordinary_sibling_copy tour two P p siblings v q vq g gi inside
      (by simpa [g,replace,fp] using pq) bad
  have zFresh : z ∉ coreImage (fun a => f a) := by
    intro hit
    obtain ⟨a,_,eq⟩ := mem_image.mp hit
    exact miss a eq
  exact ⟨f,fi,uv,miss,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,yv⟩,colors,
      virtual_child_score (by omega) pat host tour two v four f fi zone u y uv yv colors free⟩,free z zv zFresh⟩

/-- At the sibling parent the full induction hypothesis replaces the
absorption exclusion. The prescribed child images contain an ordinary
high-score directed triangle. -/
theorem sibling_high_triangle {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L) (p : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true) (v : V) (four : #(out G.Adj univ v) = 4)
    (u y : ↥(Lᶜ)) (up : u ≠ p) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val) (uy : D.Adj u.val y.val)
    (single : ∀ b : ↥(Lᶜ), D.Adj u.val b.val → b = y) (bad : ¬ Embeds D G) :
    let H := candidates G v (n + #(out D.Adj Lᶜ y.val))
    ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  classical
  let H := candidates G v (n + #(out D.Adj Lᶜ y.val))
  have pred (z : V) (zv : G.Adj z v) : ∃ w ∈ H, G.Adj w z := by
    obtain ⟨f,_,_,_,high,edge⟩ := sibling_high_child_beats_each_ordinary hn ih pat tree host tour
      two P p siblings v four u y up source uy single bad z zv
    exact ⟨f y,high,edge⟩
  have split := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host,four] at split
  obtain ⟨z,zh⟩ := card_pos.mp (show 0 < #(inc G.Adj univ v) by omega)
  obtain ⟨w,wh,_⟩ := pred z (mem_filter.mp zh).2
  let Gr : Digraph V := ⟨fun a b => G.Adj b a⟩
  let _ : DecidableRel Gr.Adj := fun a b => inferInstanceAs (Decidable (G.Adj b a))
  obtain ⟨a,ah,b,bh,c,ch,ba,cb,ac⟩ := FilteredFanWitness.triangle_of_every_vertex_has_successor (G:=Gr)
    (Reversal.reverseTour G.Adj tour) H ⟨w,wh⟩ (fun t ht => pred t (mem_filter.mp (mem_filter.mp ht).1).2)
  exact ⟨a,ah,c,ch,b,bh,ac,cb,ba⟩

/-- With an original source leaf, the two-sibling conclusion does not
require separate assumptions about the surviving neighbor or its father.
The source cannot be the common parent of two distinct deferred leaves. -/
theorem sibling_triangle_from_source_leaf {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L) (p : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true) (v : V) (four : #(out G.Adj univ v) = 4)
    (s t : W) (st : D.Adj s t) (noIn : ∀ w, ¬ D.Adj w s)
    (only : ∀ w, D.Adj s w → w = t) (bad : ¬ Embeds D G) :
    let H := candidates G v (n + #(out D.Adj Lᶜ t))
    ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  classical
  have sc : s ∈ Lᶜ := mem_compl.mpr fun hs =>
    (sink_of_plan P ⟨s,hs⟩ (siblings ⟨s,hs⟩).2).2 t st
  let u : ↥(Lᶜ) := ⟨s,sc⟩
  have up : u ≠ p := by
    intro eq
    have sp : s = p.val := congrArg Subtype.val eq
    have sub : L ⊆ {t} := by
      intro l hl
      let k : L := ⟨l,hl⟩
      exact mem_singleton.mpr (only l (((P.arcs k s).1).mpr
        ⟨sp.trans (congrArg Subtype.val (siblings k).1).symm,(siblings k).2⟩))
    have bound := card_le_card sub
    rw [two,card_singleton] at bound
    omega
  have tc : t ∈ Lᶜ := by
    apply mem_compl.mpr
    intro tl
    let k : L := ⟨t,tl⟩
    have se := ((P.arcs k s).1.mp st).1
    exact up (Subtype.ext (se.trans (congrArg Subtype.val (siblings k).1)))
  let y : ↥(Lᶜ) := ⟨t,tc⟩
  exact sibling_high_triangle hn ih pat tree host tour two P p siblings v four u y up
    (fun a => noIn a.val) st (fun b ub => Subtype.ext (only b.val ub)) bad

/-- Any two sink leaves and any source leaf of the original tree force a
high ordinary triangle in a counterexample, regardless of how their
parents are related. -/
theorem triangle_from_mixed_leaves {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2)
    (sinks : ∀ w ∈ L, #{a | D.Adj a w} = 1 ∧ ∀ a, ¬ D.Adj w a)
    (v : V) (four : #(out G.Adj univ v) = 4) (s t : W) (st : D.Adj s t)
    (noIn : ∀ w, ¬ D.Adj w s) (only : ∀ w, D.Adj s w → w = t) (bad : ¬ Embeds D G) :
    let H := candidates G v (n + #(out D.Adj Lᶜ t))
    ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  classical
  have subset : L ⊆ treeLeaves D := by
    intro w hw
    obtain ⟨inOne,stop⟩ := sinks w hw
    exact mem_filter.mpr ⟨mem_univ _,by simpa [stop] using inOne⟩
  obtain ⟨P⟩ := exists_leaf_plan_of_subset tree (by omega) subset
  have pure (l : L) : P.sink l = true := by
    by_contra neg
    exact (sinks _ l.property).2 _ (((P.arcs l (P.parent l).val).2).mpr
      ⟨rfl,Bool.eq_false_iff.mpr neg⟩)
  by_cases parents : ∃ i j : L, P.parent i ≠ P.parent j
  · obtain ⟨i,j,ij⟩ := parents
    have noPin : ¬ HasPinnedSink D G v := fun ⟨_,_,_,f,fi,_⟩ => bad ⟨f,fi⟩
    exact triangle_from_source_leaf hn ih pat tree host tour (VirtualCut.no_absorption_of_failure
      ih pat tree host tour bad) two P pure i j ij v four s t st noIn only noPin
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < L.card by omega)
    let i : L := ⟨a,ha⟩
    exact sibling_triangle_from_source_leaf hn ih pat tree host tour two P (P.parent i)
      (fun l => ⟨by_contra (fun ne => parents ⟨l,i,ne⟩),pure l⟩) v four s t st noIn only bad

/-- A triangle-free candidate set, in particular one of size at most
two, therefore gives an embedding of the original oriented tree. -/
theorem embeds_of_no_mixed_leaf_triangle {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2)
    (sinks : ∀ w ∈ L, #{a | D.Adj a w} = 1 ∧ ∀ a, ¬ D.Adj w a)
    (v : V) (four : #(out G.Adj univ v) = 4) (s t : W) (st : D.Adj s t)
    (noIn : ∀ w, ¬ D.Adj w s) (only : ∀ w, D.Adj s w → w = t)
    (acyclic : let H := candidates G v (n + #(out D.Adj Lᶜ t))
      ¬ ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) : Embeds D G := by
  by_contra bad
  exact acyclic (triangle_from_mixed_leaves hn ih pat tree host tour two sinks v four s t st noIn only bad)

#print axioms triangle_from_mixed_leaves
#print axioms embeds_of_no_mixed_leaf_triangle
#print axioms sibling_triangle_from_source_leaf
#print axioms sibling_high_child_beats_each_ordinary
#print axioms sibling_high_triangle
end SumnerLowDegree.HighTriangle
