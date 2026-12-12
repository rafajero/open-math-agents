import Branch
open Finset SimpleGraph SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Front
open Degrees HallCut
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
  {T : SimpleGraph W} {n : ℕ}

theorem exists_merge (tree : IsOrientedTree D) (card : 4 ≤ Fintype.card W)
    (noHeart : ¬ Heart220.HasFourHeart D) :
    ∃ r x z, x ≠ z ∧ D.Adj x r ∧ D.Adj z r := by
  obtain ⟨s,t,ne,hs,ht⟩ := Heart220.two_sources_of_noFourHeart D tree card noHeart
  obtain ⟨U,ut,ori⟩ := tree
  by_contra! no
  have step {a b : W} (ab : U.Adj a b) (ha : Relation.ReflTransGen D.Adj s a) :
      Relation.ReflTransGen D.Adj s b := by
    by_cases e : D.Adj a b
    · exact ha.tail e
    have ba := (ori.2 _ _ ab.symm).mpr e
    rcases ha.cases_tail with h | ⟨u,hu,ua⟩
    · exact (hs b (h ▸ ba)).elim
    · have eq : u = b := by
        by_contra h
        exact no a u b h ua ba
      exact eq ▸ hu
  have walk {a b : W} (w : U.Walk a b) :
      Relation.ReflTransGen D.Adj s a → Relation.ReflTransGen D.Adj s b := by
    induction w with
    | nil => exact id
    | cons e _ ih => exact fun h => ih (step e h)
  rcases (walk (ut.connected.preconnected s t).some .refl).cases_tail with e|⟨a,_,h⟩
  · exact ne e.symm
  · exact ht a h

/-- Two distinct incoming branches with a sink leaf each, meeting at a
parent of a third sink leaf, suffice regardless of the rest of the tree. -/
theorem merge_cut (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tr : T.IsTree) (ori : D.IsOrientation T)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (v : V) (degree : #(out G.Adj univ v) ≤ 4)
    (r x z a b c : W) (xz : x ≠ z) (xr : D.Adj x r) (zr : D.Adj z r)
    (rc : D.Adj r c) (aa : a ∈ side T x r) (bb : b ∈ side T z r)
    (leaves : ∀ l ∈ ({a,b,c} : Finset W), l ∈ treeLeaves D ∧ ∀ w, ¬ D.Adj l w) :
    Embeds D G := by
  classical
  have X := ori.1 _ _ xr
  have Z := ori.1 _ _ zr
  have dis := sides_disjoint tr X Z xz
  have ab : a ≠ b := fun e => Finset.disjoint_left.mp dis aa (e.symm ▸ bb)
  have off (u : W) (ur : D.Adj u r) : c ∉ side T u r := by
    intro h
    have edge := ori.1 _ _ ur
    have cu := (edge_exit tr edge h (far tr edge) (ori.1 _ _ rc).symm).1
    exact (ori.2 _ _ edge).mp ur (cu ▸ rc)
  have ac : a ≠ c := fun e => off x xr (e ▸ aa)
  have bc : b ≠ c := fun e => off z zr (e ▸ bb)
  let L : Finset W := {a,b,c}
  have three : L.card = 3 := by simp [L,ab,ac,bc]
  have tree : IsOrientedTree D := ⟨T,tr,ori⟩
  obtain ⟨P⟩ := exists_leaf_plan_of_subset tree (by omega)
    (L := L) (fun l h => (leaves l h).1)
  have sink (l : L) : P.sink l = true := by
    by_contra! h
    have f : P.sink l = false := by simpa using h
    exact (leaves l l.property).2 _ ((P.arcs l _).2.mpr ⟨rfl,f⟩)
  let j : L := ⟨c,by simp [L]⟩
  have jr : r = (P.parent j).val := ((P.arcs j r).1.mp rc).1
  have enough (u : W) (ur : D.Adj u r) (i : L) (mem : i.val ∈ side T u r)
      (small : 2*(side T u r).card ≤ n) : Embeds D G := by
    let A := side T u r \ L
    have edge := ori.1 _ _ ur
    have pred (s t : W) (st : D.Adj s t) (inT : t ∈ side T u r) : s ∈ side T u r := by
      by_contra outS
      obtain ⟨tu,sr⟩ := edge_exit tr edge inT outS (ori.1 _ _ st).symm
      exact (ori.2 _ _ edge).mp ur (by rw [← tu,← sr]; exact st)
    have pi : (P.parent i).val ∈ A :=
      mem_sdiff.mpr ⟨pred _ _ ((P.arcs i _).1.mpr ⟨rfl,sink i⟩) mem,
        mem_compl.mp (P.parent i).property⟩
    have fit : 2*A.card+2 ≤ n := by
      have lt : A.card < (side T u r).card := card_lt_card
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h mem)).2 i.property⟩
      omega
    apply embeds_of_inward_boundary (by omega) ih pat tree host tour v degree P sink three A fit i pi
    · intro s t st h
      exact mem_sdiff.mpr ⟨pred _ _ st (mem_sdiff.mp h).1,mem_compl.mp s.property⟩
    · intro s t st h k
      have ot : t.val ∉ side T u r := fun m => k (mem_sdiff.mpr ⟨m,mem_compl.mp t.property⟩)
      have eq := (edge_exit tr edge (mem_sdiff.mp h).1 ot (ori.1 _ _ st)).2
      exact ⟨j,Subtype.ext (eq.trans jr).symm⟩
  have sum := card_le_univ (side T x r ∪ side T z r)
  rw [card_union_of_disjoint dis,pat] at sum
  by_cases h : 2*(side T x r).card ≤ n
  · exact enough x xr ⟨a,by simp [L]⟩ aa h
  · exact enough z zr ⟨b,by simp [L]⟩ bb (by omega)

/-- No source leaves and a sink leaf at each branching vertex. No restriction
on the length or orientation of any of the links between such vertices. -/
theorem all_lengths (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (heart : ¬ Heart220.HasFourHeart D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (v : V) (low : #(out G.Adj univ v) ≤ 4 ∨ #(inc G.Adj univ v) ≤ 4)
    (pure : ∀ l ∈ treeLeaves D, ∀ w, ¬ D.Adj l w)
    (centers : ∀ r, 3 ≤ #(univ.filter (fun u => D.Adj r u ∨ D.Adj u r)) →
      ∃ c ∈ treeLeaves D, D.Adj r c) :
    Embeds D G := by
  classical
  rcases low with degree | degree
  · obtain ⟨r,x,z,xz,xr,zr⟩ := exists_merge tree (by omega) heart
    by_cases sink : ∀ w, ¬ D.Adj r w
    · apply FourInternal.embeds_of_internal_sink hn ih pat tree host tour r sink _ v degree
      intro one
      obtain ⟨u,eq⟩ := card_eq_one.mp one
      have ex : x ∈ ({u} : Finset W) := eq ▸ (mem_filter.mpr ⟨mem_univ _,xr⟩ :
        x ∈ univ.filter (fun t => D.Adj t r))
      have ez : z ∈ ({u} : Finset W) := eq ▸ (mem_filter.mpr ⟨mem_univ _,zr⟩ :
        z ∈ univ.filter (fun t => D.Adj t r))
      exact xz ((mem_singleton.mp ex).trans (mem_singleton.mp ez).symm)
    push Not at sink
    obtain ⟨w,rw⟩ := sink
    obtain ⟨U,tr,ori⟩ := tree
    have xw : x ≠ w := fun e => (ori.2 _ _ (ori.1 _ _ xr)).mp xr (e.symm ▸ rw)
    have zw : z ≠ w := fun e => (ori.2 _ _ (ori.1 _ _ zr)).mp zr (e.symm ▸ rw)
    obtain ⟨c,hc,rc⟩ := centers r (by
      have size : ({x,z,w} : Finset W).card = 3 := by simp [xz,xw,zw]
      rw [← size]
      exact card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ _,Or.inr xr⟩)
        (insert_subset (mem_filter.mpr ⟨mem_univ _,Or.inr zr⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,Or.inl rw⟩)))))
    have leaf (l : W) (h : ∃! a, U.Adj l a) : l ∈ treeLeaves D := by
      obtain ⟨a,la,uniq⟩ := h
      apply mem_filter.mpr
      refine ⟨mem_univ _,card_eq_one.mpr ⟨a,?_⟩⟩
      ext b
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · rintro (ab|ba)
        · exact uniq b (ori.1 _ _ ab)
        · exact uniq b (ori.1 _ _ ba).symm
      · rintro rfl
        exact or_iff_not_imp_left.mpr (fun no => (ori.2 _ _ la.symm).mpr no)
    obtain ⟨a,aa,ha⟩ := side_leaf tr (ori.1 _ _ xr)
    obtain ⟨b,bb,hb⟩ := side_leaf tr (ori.1 _ _ zr)
    apply merge_cut hn ih pat tr ori host tour v degree r x z a b c xz xr zr rc aa bb
    intro l hl
    have hl' : l ∈ treeLeaves D := by
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl|rfl
      · exact leaf _ ha
      · exact leaf _ hb
      · exact hc
    exact ⟨hl',pure _ hl'⟩
  · obtain ⟨s,_,_,hs,_⟩ := Heart220.two_sources_of_noFourHeart D tree (by omega) heart
    apply FourInternal.embeds_of_internal_source hn ih pat tree host tour s hs _ v degree
    intro one
    have mem : s ∈ treeLeaves D := by
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simpa [hs] using one⟩
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #(univ.filter fun t => D.Adj s t) by omega)
    exact pure _ mem _ (mem_filter.mp hw).2

#print axioms exists_merge
#print axioms merge_cut
#print axioms all_lengths
end SumnerLowDegree.Front
