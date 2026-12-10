import RemoteBranch
open Finset SimpleGraph SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.IncomingSources
open Degrees HallCut
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

/-- A nonempty predecessor-closed set in an oriented forest contains a
source of the full orientation. Selecting one predecessor at each vertex
would inject the vertices into the edges of a spanning tree of the set. -/
theorem source_in_closed (tree : IsOrientedTree D) (C : Finset W) (pos : C.Nonempty)
    (closed : ∀ w ∈ C, ∀ a, D.Adj a w → a ∈ C) : ∃ w ∈ C, ∀ a, ¬ D.Adj a w := by
  classical
  obtain ⟨T,ht,ori⟩ := tree
  by_contra! none
  have choosePred (w : C) : ∃ x : C, D.Adj x.val w.val := by
    obtain ⟨x,xw⟩ := none w.val w.property
    exact ⟨⟨x,closed _ w.property x xw⟩,xw⟩
  choose pred edge using choosePred
  let _ : Nonempty C := ⟨⟨pos.choose,pos.choose_spec⟩⟩
  let S := T.induce (C : Set W)
  have subset : S ≤ (⊤ : SimpleGraph C) := le_top
  obtain ⟨F,sub,_,ft⟩ := (connected_top (V:=C)).exists_isTree_le_of_le_of_isAcyclic subset
    (ht.isAcyclic.induce (C : Set W))
  let e (w : C) : Sym2 C := s(pred w,w)
  have ei : Function.Injective e := by
    intro w z eq
    rcases Sym2.eq_iff.mp eq with h | h
    · exact h.2
    · have wz : D.Adj w.val z.val := h.2.symm ▸ edge z
      have zw : D.Adj z.val w.val := h.1 ▸ edge w
      exact ((ori.2 _ _ (ori.1 _ _ wz)).mp wz zw).elim
  have inside : univ.image e ⊆ F.edgeFinset := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    apply mem_edgeFinset.mpr
    exact sub (show S.Adj (pred w) w from ori.1 _ _ (edge w))
  have size := card_le_card inside
  rw [card_image_of_injective _ ei,card_univ] at size
  have edges := ft.card_edgeFinset
  omega

/-- Two disjoint incoming pieces containing source leaves cannot both exceed
the induction threshold of the remote pool. -/
theorem embeds_of_two_source_regions {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (host : Fintype.card V=2*n-2)
    (tour : G.IsTournament) (two : L.card=2) (P : LeafPlan D L) (p : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l=p ∧ P.sink l=true) (v : V) (four : #(out G.Adj univ v)=4)
    (width : ∀ x, G.Adj x v → #(out G.Adj (out G.Adj univ v) x) ≤ 3)
    (A B : Finset W) (dis : Disjoint A B)
    (piece : ∀ C ∈ ({A,B} : Finset (Finset W)), C ⊆ Lᶜ ∧ p.val ∉ C ∧
      (∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C → (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val) ∧
      ∃ s ∈ C, ∃ t, D.Adj s t ∧ (∀ w, ¬ D.Adj w s) ∧ ∀ w, D.Adj s w → w=t) : Embeds D G := by
  classical
  have choose (C : Finset W) (hC : C ∈ ({A,B} : Finset (Finset W))) (small : 2*C.card-2 ≤ n-1) :
      Embeds D G := by
    obtain ⟨sub,pc,cross,s,sc,t,st,noIn,only⟩ := piece C hC
    exact RemoteBranch.embeds_of_small_source_branch hn ih pat tree host tour two P p siblings v four
      width ⟨s,sub sc⟩ t st noIn only C sub sc pc cross small
  have sub : A ∪ B ⊆ Lᶜ := union_subset (piece A (by simp)).1 (piece B (by simp)).1
  have size := card_le_card sub
  rw [card_union_of_disjoint dis,card_compl,pat,two] at size
  by_cases aSmall : 2*A.card-2 ≤ n-1
  · exact choose A (by simp) aSmall
  · exact choose B (by simp) (by omega)

omit [DecidableRel D.Adj] in
/-- Cutting two incoming edges of an oriented tree gives two disjoint
nonempty regions whose only boundary arcs point to their common head. -/
theorem two_predecessor_regions (tree : IsOrientedTree D) (p b c : W)
    (bc : b ≠ c) (bp : D.Adj b p) (cp : D.Adj c p) :
    ∃ A B : Finset W, Disjoint A B ∧ ∀ C ∈ ({A,B} : Finset (Finset W)),
      C.Nonempty ∧ p ∉ C ∧ ∀ x ∈ C, ∀ z ∉ C, (D.Adj x z → z=p) ∧ ¬ D.Adj z x := by
  classical
  obtain ⟨T,ht,ori⟩ := tree
  let Z : Set (Sym2 W) := {s(b,p),s(c,p)}
  let H := T.deleteEdges Z
  let C (w : W) := univ.filter (H.Reachable w)
  have side (x z : W) : z ∈ C x ↔ H.Reachable x z := by simp [C]
  have oneCut (w : W) (wp : D.Adj w p) : ¬ (T.deleteEdges {s(w,p)}).Reachable w p :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic (ori.1 _ _ wp))
  have lift (w : W) (hw : w=b ∨ w=c) : H ≤ T.deleteEdges {s(w,p)} := by
    apply deleteEdges_anti
    apply Set.singleton_subset_iff.mpr
    rcases hw with rfl | rfl <;> simp [Z]
  have noP (w : W) (hw : w=b ∨ w=c) : p ∉ C w := by
    intro hit
    exact oneCut w (hw.elim (fun e => e.symm ▸ bp) (fun e => e.symm ▸ cp))
      (((side w p).mp hit).mono (lift w hw))
  have cp' : c ≠ p := fun eq => T.loopless.irrefl p (eq ▸ ori.1 c p cp)
  have survives : (T.deleteEdges {s(b,p)}).Adj c p := by
    apply deleteEdges_adj.mpr
    exact ⟨ori.1 _ _ cp,by simp [Sym2.eq,bc.symm,cp']⟩
  have dis : Disjoint (C b) (C c) := disjoint_left.mpr fun z bz cz =>
    oneCut b bp ((((side _ _).mp bz).trans ((side _ _).mp cz).symm).mono (lift b (Or.inl rfl))
      |>.trans survives.reachable)
  have removed {x z : W} (xp : x ≠ p) (xz : s(x,z) ∈ Z) : z = p ∧ D.Adj x p := by
    have eq : s(x,z) = s(b,p) ∨ s(x,z) = s(c,p) := by simpa [Z] using xz
    rcases eq with eq | eq
    · rcases Sym2.eq_iff.mp eq with e | e
      · exact ⟨e.2,e.1.symm ▸ bp⟩
      · exact (xp e.1).elim
    · rcases Sym2.eq_iff.mp eq with e | e
      · exact ⟨e.2,e.1.symm ▸ cp⟩
      · exact (xp e.1).elim
  have shape (w : W) (hw : w=b ∨ w=c) : (C w).Nonempty ∧ p ∉ C w ∧
      ∀ x ∈ C w, ∀ z ∉ C w, (D.Adj x z → z=p) ∧ ¬ D.Adj z x := by
    refine ⟨⟨w,(side _ _).mpr Reachable.rfl⟩,noP w hw,?_⟩
    intro x xC z zC
    have xp : x ≠ p := fun e => noP w hw (e ▸ xC)
    have missing (adj : T.Adj x z) : s(x,z) ∈ Z := by
      by_contra no
      have step : H.Adj x z := deleteEdges_adj.mpr ⟨adj,no⟩
      exact zC ((side _ _).mpr (((side _ _).mp xC).trans step.reachable))
    refine ⟨fun e => (removed xp (missing (ori.1 x z e))).1,?_⟩
    intro zx
    obtain ⟨zp,xpEdge⟩ := removed xp (missing (ori.1 _ _ zx).symm)
    exact ((ori.2 _ _ (ori.1 _ _ xpEdge)).mp xpEdge) (zp ▸ zx)
  refine ⟨C b,C c,dis,?_⟩
  intro K hK
  rcases mem_insert.mp hK with rfl | h
  · exact shape b (Or.inl rfl)
  · rw [mem_singleton.mp h]
    exact shape c (Or.inr rfl)

/-- If every original source is a leaf, two incoming neighbors at the
sibling parent produce two disjoint source-bearing regions. This settles
the width-three case for such parents at every distance. -/
theorem embeds_of_two_incoming_and_leaf_sources {n : ℕ} (hn : 5 ≤ n)
    (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament) (two : L.card = 2)
    (P : LeafPlan D L) (p : ↥(Lᶜ)) (siblings : ∀ l, P.parent l=p ∧ P.sink l=true)
    (v : V) (four : #(out G.Adj univ v)=4)
    (width : ∀ x, G.Adj x v → #(out G.Adj (out G.Adj univ v) x) ≤ 3)
    (sources : ∀ s, (∀ w, ¬ D.Adj w s) → ∃ t, D.Adj s t ∧ ∀ w, D.Adj s w → w=t)
    (incoming : 2 ≤ #(inc D.Adj univ p.val)) : Embeds D G := by
  classical
  obtain ⟨b,bin,c,cin,bc⟩ := one_lt_card.mp incoming
  obtain ⟨A,B,dis,regions⟩ := two_predecessor_regions tree p.val b c bc (mem_filter.mp bin).2 (mem_filter.mp cin).2
  apply embeds_of_two_source_regions hn ih pat tree host tour two P p siblings v four width A B dis
  intro C hC
  obtain ⟨pos,pc,cross⟩ := regions C hC
  have closed (x : W) (xc : x ∈ C) (z : W) (zx : D.Adj z x) : z ∈ C := by
    by_contra outside
    exact (cross x xc z outside).2 zx
  have sub : C ⊆ Lᶜ := by
    intro x xc
    apply mem_compl.mpr
    intro xl
    let k : L := ⟨x,xl⟩
    have px : D.Adj p.val x := ((P.arcs k p.val).1).mpr
      ⟨(congrArg Subtype.val (siblings k).1).symm,(siblings k).2⟩
    exact pc (closed x xc p.val px)
  obtain ⟨s,sc,noIn⟩ := source_in_closed tree C pos closed
  obtain ⟨t,st,only⟩ := sources s noIn
  exact ⟨sub,pc,fun a b outside => ⟨fun ab => Subtype.ext ((cross a.val a.property _ outside).1 ab),
    (cross a.val a.property _ outside).2⟩,s,sc,t,st,noIn,only⟩

/-- For a sibling parent with two incoming arcs, the width-one condition
on sources can be stated directly on the double pruning. Its sources away
from the parent keep all of their outgoing arcs in the original tree. -/
theorem embeds_of_two_incoming_and_pruned_sources {n : ℕ} (hn : 5 ≤ n)
    (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament) (two : L.card = 2)
    (P : LeafPlan D L) (p : ↥(Lᶜ)) (siblings : ∀ l, P.parent l=p ∧ P.sink l=true)
    (v : V) (four : #(out G.Adj univ v)=4)
    (width : ∀ x, G.Adj x v → #(out G.Adj (out G.Adj univ v) x) ≤ 3)
    (sources : ∀ s : ↥(Lᶜ), (∀ w : ↥(Lᶜ), ¬ D.Adj w.val s.val) → #(out D.Adj Lᶜ s.val) ≤ 1)
    (incoming : 2 ≤ #(inc D.Adj univ p.val)) : Embeds D G := by
  classical
  obtain ⟨b,bin,c,cin,bc⟩ := one_lt_card.mp incoming
  obtain ⟨A,B,dis,regions⟩ := two_predecessor_regions tree p.val b c bc (mem_filter.mp bin).2 (mem_filter.mp cin).2
  apply embeds_of_two_source_regions hn ih pat tree host tour two P p siblings v four width A B dis
  intro C hC
  obtain ⟨pos,pc,cross⟩ := regions C hC
  have closed (x : W) (xc : x ∈ C) (z : W) (zx : D.Adj z x) : z ∈ C := by
    by_contra outside
    exact (cross x xc z outside).2 zx
  have sub : C ⊆ Lᶜ := by
    intro x xc
    apply mem_compl.mpr
    intro xl
    let k : L := ⟨x,xl⟩
    have px : D.Adj p.val x := ((P.arcs k p.val).1).mpr
      ⟨(congrArg Subtype.val (siblings k).1).symm,(siblings k).2⟩
    exact pc (closed x xc p.val px)
  obtain ⟨s,sc,noIn⟩ := source_in_closed tree C pos closed
  let u : ↥(Lᶜ) := ⟨s,sub sc⟩
  have small := sources u (fun w => noIn w.val)
  have sp : s ≠ p.val := fun e => pc (e ▸ sc)
  have remains (x : W) (sx : D.Adj s x) : x ∈ Lᶜ := by
    apply mem_compl.mpr
    intro xl
    let k : L := ⟨x,xl⟩
    exact sp (((P.arcs k s).1.mp sx).1.trans (congrArg Subtype.val (siblings k).1))
  obtain ⟨T,ht,ori⟩ := tree
  have ntriv : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let _ : Nontrivial W := ntriv
  obtain ⟨t,adj⟩ := ht.connected.preconnected.exists_adj_of_nontrivial s
  have st : D.Adj s t := (ori.2 s t adj).mpr (noIn t)
  have first : t ∈ out D.Adj Lᶜ u.val := mem_filter.mpr ⟨remains t st,st⟩
  exact ⟨sub,pc,fun a w outside => ⟨fun aw => Subtype.ext ((cross _ a.property _ outside).1 aw),
    (cross _ a.property _ outside).2⟩,s,sc,t,st,noIn,
    fun w sw => card_le_one.mp small w (mem_filter.mpr ⟨remains w sw,sw⟩) t first⟩

#print axioms embeds_of_two_incoming_and_pruned_sources
#print axioms two_predecessor_regions
#print axioms embeds_of_two_incoming_and_leaf_sources
#print axioms source_in_closed
#print axioms embeds_of_two_source_regions
end SumnerLowDegree.IncomingSources
