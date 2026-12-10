import SiblingHighTriangle
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.RemotePool
open Degrees HallCut VirtualSource

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

/-- All vertices outside the real copy and the pivot remain available for
a branch with its boundary directed into the sibling parent. -/
structure Pool (D : Digraph W) (L : Finset W) (G : Digraph V) (n : ℕ)
    (p u : ↥(Lᶜ)) (v : V) where
  q : V
  R : Finset V
  g : ThreeLeafPin.Copy D L G
  inj : Function.Injective g
  root : g u = q
  ordinary : ∀ a : ↥(Lᶜ), a ≠ u → G.Adj (g a) v
  vFree : ∀ a, g a ≠ v
  vq : G.Adj v q
  pv : G.Adj (g p) v
  pq : G.Adj (g p) q
  exactSet : R = (insert v (coreImage (fun a => g a)))ᶜ
  size : R.card = n-1
  toParent : ∀ z ∈ R, G.Adj z (g p)

/-- A fourth color missed by the sole virtual child repairs that copy.
Every other color is beaten by the child, and all positions outside the
real copy and the pivot point into the sibling parent. -/
theorem pool_from_virtual_copy {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L) (p : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true) (v : V) (four : #(out G.Adj univ v) = 4)
    (u y : ↥(Lᶜ)) (up : u ≠ p) (uy : D.Adj u.val y.val)
    (single : ∀ b : ↥(Lᶜ), D.Adj u.val b.val → b = y) (bad : ¬ Embeds D G)
    (f : ThreeLeafPin.Copy D L (virtual G v)) (fi : Function.Injective f) (uv : f u = v)
    (zone : ∀ a, f a = v ∨ G.Adj (f a) v) (width : #(out G.Adj (out G.Adj univ v) (f y)) ≤ 3) :
    ∃ A : Pool D L G n p u v, (∀ a : ↥(Lᶜ), a ≠ u → A.g a = f a) ∧
      G.Adj A.q (f y) ∧ out G.Adj (out G.Adj univ v) (f y) = (out G.Adj univ v).erase A.q := by
  classical
  let Q := out G.Adj univ v
  have fp : f p ≠ v := fun e => up (fi (uv.trans e.symm))
  have edge : f y ≠ v ∧ (f u = v ∨ G.Adj (f u) (f y)) := f.map_adj' uy
  have ordinaryY := (zone y).resolve_left edge.1
  have rep (c : V) (cy : G.Adj c (f y)) (a b : ↥(Lᶜ)) (av : f a = v) (ab : D.Adj a.val b.val) :
      G.Adj c (f b) := (single b (fi (av.trans uv.symm) ▸ ab)).symm ▸ cy
  have missing : (Q \ out G.Adj Q (f y)).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset (show out G.Adj Q (f y) ⊆ Q from filter_subset _ _)]
    change Q.card = 4 at four
    change #(out G.Adj Q (f y)) ≤ 3 at width
    omega
  obtain ⟨q,hq⟩ := missing
  obtain ⟨qQ,qmiss⟩ := mem_sdiff.mp hq
  have vq := (mem_filter.mp qQ).2
  have distinct (r : V) (rQ : r ∈ Q) : f y ≠ r := fun e =>
    (tour.2 _ v edge.1).mp ordinaryY (e.symm ▸ (mem_filter.mp rQ).2)
  have qy := (tour.2 q (f y) (distinct q qQ).symm).mpr (fun yq => qmiss (mem_filter.mpr ⟨qQ,yq⟩))
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < L.card by omega)
  let l : L := ⟨s,hs⟩
  have parent := congrArg Subtype.val (siblings l).1
  have ps : D.Adj p.val s := ((P.arcs l p.val).1).mpr ⟨parent.symm,(siblings l).2⟩
  have leaf : (∀ x, D.Adj x s → x = p.val) ∧ (∀ x, ¬ D.Adj s x) :=
    ⟨fun x xs => ((P.arcs l x).1.mp xs).1.trans parent,(sink_of_plan P l (siblings l).2).2⟩
  obtain ⟨r,vr,pr,_,_⟩ := FilteredFanWitness.common_scored_successor (by omega) ih pat tree host
    tour p.val s ps leaf bad v (f p)
  have rq := sibling_win_eq_replacement tour two P p siblings v f fi zone fp q ⟨vq,rep q qy⟩ bad r vr pr
  have pq : G.Adj (f p) q := rq ▸ pr
  have mask : out G.Adj Q (f y) = Q.erase q := by
    ext z
    constructor
    · intro zy
      exact mem_erase.mpr ⟨fun e => qmiss (e ▸ zy),(mem_filter.mp zy).1⟩
    · intro hz
      obtain ⟨zq,zQ⟩ := mem_erase.mp hz
      refine mem_filter.mpr ⟨zQ,?_⟩
      by_contra miss
      have zy := (tour.2 z (f y) (distinct z zQ).symm).mpr miss
      exact zq (sibling_win_eq_replacement tour two P p siblings v f fi zone fp z
        ⟨(mem_filter.mp zQ).2,rep z zy⟩ bad q vq pq).symm
  obtain ⟨g,gi,ag,ret⟩ := VirtualSource.repair tour v q vq f fi zone (rep q qy)
  have agree (a : ↥(Lᶜ)) (au : a ≠ u) : g a = f a := by
    have av : f a ≠ v := fun e => au (fi (e.trans uv.symm))
    simpa [replace,av] using ag a
  have gp := agree p up.symm
  have pv : G.Adj (g p) v := gp.symm ▸ (zone p).resolve_left fp
  have vfree (a : ↥(Lᶜ)) := (ret a).1
  let C := coreImage (fun a => g a)
  let R := (insert v C)ᶜ
  have vf : v ∉ C := by
    intro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    exact vfree a eq
  have sz : C.card = n-2 := by
    rw [show C = univ.image (fun a => g a) from rfl,card_image_of_injective _ gi,card_univ,
      Fintype.card_coe,card_compl,pat,two]
  have rs : R.card = n-1 := by
    rw [show R = (insert v C)ᶜ from rfl,card_compl,host,card_insert_of_notMem vf,sz]
    omega
  have toP (z : V) (zr : z ∈ R) : G.Adj z (g p) := by
    have outside : z ≠ v ∧ z ∉ C := by simpa only [R,mem_compl,mem_insert,not_or] using zr
    have ne : z ≠ g p := fun e => outside.2 (e.symm ▸ mem_image_of_mem (fun a => g a) (mem_univ p))
    apply (tour.2 _ _ ne).mpr
    intro pz
    have sub : ({z,v} : Finset V) ⊆ out G.Adj Cᶜ (g p) :=
      insert_subset (mem_filter.mpr ⟨mem_compl.mpr outside.2,pz⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_compl.mpr vf,pv⟩))
    have enough := card_le_card sub
    rw [card_pair outside.1] at enough
    have low := ThreeLeafPin.few_free P p siblings g gi bad
    change #(out G.Adj Cᶜ (g p)) < L.card at low
    omega
  refine ⟨⟨q,R,g,gi,by simpa [replace,uv] using ag u,?_,vfree,vq,pv,gp.symm ▸ pq,rfl,rs,toP⟩,
    agree,qy,mask⟩
  intro a au
  rw [agree a au]
  exact (zone a).resolve_left (fun e => au (fi (e.trans uv.symm)))

/-- A source of the pruning can be specified before constructing the pool. -/
theorem pool_of_unique_child {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L) (p : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true) (v : V) (four : #(out G.Adj univ v) = 4)
    (width : ∀ x, G.Adj x v → #(out G.Adj (out G.Adj univ v) x) ≤ 3)
    (u y : ↥(Lᶜ)) (up : u ≠ p) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val)
    (uy : D.Adj u.val y.val) (single : ∀ b : ↥(Lᶜ), D.Adj u.val b.val → b = y)
    (bad : ¬ Embeds D G) : Nonempty (Pool D L G n p u v) := by
  obtain ⟨z,zQ⟩ := card_pos.mp (show 0 < #(out G.Adj univ v) by omega)
  have vz := (mem_filter.mp zQ).2
  obtain ⟨f,fi,uv,zone,_⟩ := PrescribedCut.copy_at_source hn ih pat tree host tour two v four.le u
    source z (fun e => tour.1 v (e ▸ vz))
  have edge : f y ≠ v ∧ (f u = v ∨ G.Adj (f u) (f y)) := f.map_adj' uy
  obtain ⟨a,_⟩ := pool_from_virtual_copy hn ih pat tree host tour two P p siblings v four u y up uy
    single bad f fi uv zone (width (f y) ((zone y).resolve_left edge.1))
  exact ⟨a⟩

/-- An original source leaf is automatically distinct from the parent of two
sink siblings, and its sole neighbor is retained. -/
theorem pool_of_source_leaf {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L) (p : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true) (v : V) (four : #(out G.Adj univ v) = 4)
    (width : ∀ x, G.Adj x v → #(out G.Adj (out G.Adj univ v) x) ≤ 3)
    (u : ↥(Lᶜ)) (t : W) (st : D.Adj u.val t) (noIn : ∀ w, ¬ D.Adj w u.val)
    (only : ∀ w, D.Adj u.val w → w = t) (bad : ¬ Embeds D G) : Nonempty (Pool D L G n p u v) := by
  classical
  have up : u ≠ p := by
    intro eq
    have sp := congrArg Subtype.val eq
    have sub : L ⊆ {t} := by
      intro l hl
      let k : L := ⟨l,hl⟩
      exact mem_singleton.mpr (only l (((P.arcs k u.val).1).mpr
        ⟨sp.trans (congrArg Subtype.val (siblings k).1).symm,(siblings k).2⟩))
    have bound := card_le_card sub
    rw [two,card_singleton] at bound
    omega
  have tc : t ∈ Lᶜ := by
    apply mem_compl.mpr
    intro tl
    let k : L := ⟨t,tl⟩
    have se := ((P.arcs k u.val).1.mp st).1
    exact up (Subtype.ext (se.trans (congrArg Subtype.val (siblings k).1)))
  exact pool_of_unique_child hn ih pat tree host tour two P p siblings v four width u ⟨t,tc⟩ up
    (fun a => noIn a.val) st (fun b ub => Subtype.ext (only b.val ub)) bad

omit [DecidableRel D.Adj] in
/-- The pool separates into exactly the unused ordinary vertices and the
three colors other than the one reserved for the sibling. -/
theorem pool_partition {n : ℕ} (hn : 5 ≤ n) (tour : G.IsTournament) {p u : ↥(Lᶜ)}
    {v : V} (four : #(out G.Adj univ v) = 4) (A : Pool D L G n p u v) :
    let I := inc G.Adj univ v
    let Q := out G.Adj univ v
    let O := I \ coreImage (fun a => A.g a)
    O.card = n-4 ∧ (Q.erase A.q).card = 3 ∧ Disjoint O (Q.erase A.q) ∧ A.R = O ∪ Q.erase A.q := by
  classical
  let I := inc G.Adj univ v
  let Q := out G.Adj univ v
  let C := coreImage (fun a => A.g a)
  let O := I \ C
  have vq := A.vq
  have qQ : A.q ∈ Q := mem_filter.mpr ⟨mem_univ _,vq⟩
  have qc : A.q ∈ C := A.root ▸ mem_image_of_mem (fun a => A.g a) (mem_univ u)
  have qsize : (Q.erase A.q).card = 3 := by rw [card_erase_of_mem qQ,show Q.card = 4 from four]
  have dis : Disjoint O (Q.erase A.q) := disjoint_left.mpr (fun z hz hq => by
    have zv := (mem_filter.mp (mem_sdiff.mp hz).1).2
    have vz := (mem_filter.mp (mem_erase.mp hq).2).2
    exact (tour.2 z v (fun e => tour.1 v (e ▸ zv))).mp zv vz)
  have part : A.R = O ∪ Q.erase A.q := by
    ext z
    rw [A.exactSet]
    simp only [mem_compl,mem_insert,not_or,mem_union]
    constructor
    · rintro ⟨zv,zc⟩
      by_cases ordinary : G.Adj z v
      · exact Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ordinary⟩,zc⟩)
      · exact Or.inr (mem_erase.mpr ⟨fun e => zc (e.symm ▸ qc),
          mem_filter.mpr ⟨mem_univ _,(tour.2 v z (Ne.symm zv)).mpr ordinary⟩⟩)
    · rintro (zo | zq)
      · have ⟨zi,zc⟩ := mem_sdiff.mp zo
        have zv := (mem_filter.mp zi).2
        exact ⟨fun e => tour.1 v (e ▸ zv),zc⟩
      · obtain ⟨neq,zQ⟩ := mem_erase.mp zq
        have vz := (mem_filter.mp zQ).2
        have zv : z ≠ v := fun e => tour.1 v (e ▸ vz)
        refine ⟨zv,?_⟩
        intro used
        obtain ⟨a,_,eq⟩ := mem_image.mp used
        by_cases au : a = u
        · subst a
          exact neq (eq.symm.trans A.root)
        · exact (tour.2 v z zv.symm).mp vz (eq ▸ A.ordinary a au)
  have count := A.size
  rw [part,card_union_of_disjoint dis,qsize] at count
  exact ⟨by change O.card = n-4; omega,qsize,dis,part⟩

omit [DecidableRel D.Adj] in
/-- Repair changes only the virtual source, from the pivot to a color.
The unused ordinary positions in a tracked pool are therefore exactly
the unused ordinary positions of the original virtual copy. -/
theorem tracked_ordinary_free {n : ℕ} (tour : G.IsTournament) {p u : ↥(Lᶜ)}
    {v : V} (A : Pool D L G n p u v) (f : ThreeLeafPin.Copy D L (virtual G v))
    (uv : f u = v) (same : ∀ a : ↥(Lᶜ), a ≠ u → A.g a = f a) :
    inc G.Adj univ v \ coreImage (fun a => A.g a) = inc G.Adj univ v \ coreImage (fun a => f a) := by
  classical
  ext z
  simp only [mem_sdiff]
  by_cases hz : z ∈ inc G.Adj univ v
  · have zv := (mem_filter.mp hz).2
    have zn : z ≠ v := fun e => tour.1 v (e ▸ zv)
    have zq : z ≠ A.q := fun e => (tour.2 z v zn).mp zv (e.symm ▸ A.vq)
    have hit : z ∈ coreImage (fun a => A.g a) ↔ z ∈ coreImage (fun a => f a) := by
      constructor
      · intro h
        obtain ⟨a,_,eq⟩ := mem_image.mp h
        have au : a ≠ u := fun e => zq (eq.symm.trans ((congrArg (fun a => A.g a) e).trans A.root))
        exact mem_image.mpr ⟨a,mem_univ _,(same a au).symm.trans eq⟩
      · intro h
        obtain ⟨a,_,eq⟩ := mem_image.mp h
        have au : a ≠ u := fun e => zn (eq.symm.trans ((congrArg (fun a => f a) e).trans uv))
        exact mem_image.mpr ⟨a,mem_univ _,(same a au).trans eq⟩
    simp [hz,hit]
  · simp [hz]

#print axioms pool_partition
#print axioms tracked_ordinary_free
#print axioms pool_from_virtual_copy
#print axioms pool_of_unique_child
#print axioms pool_of_source_leaf
end SumnerLowDegree.RemotePool
