import RecycledBranch

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.BinarySource
open Degrees HallCut VirtualSource

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}
    {n : ℕ} {p u y z : ↥(Lᶜ)} {v : V}

/-- One compatible color gives the same sibling-parent reserve as for a
source with a unique child. This construction allows any source degree. -/
theorem pool_from_compatible_color (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (incoming : ∃ r : ↥(Lᶜ), D.Adj r.val p.val) (bad : ¬ Embeds D G)
    (f : ThreeLeafPin.Copy D L (virtual G v)) (fi : Function.Injective f) (uv : f u = v)
    (zone : ∀ a, f a = v ∨ G.Adj (f a) v) (q : V) (can : CanReplace v f q) :
    ∃ A : RemotePool.Pool D L G n p u v, A.q = q ∧
      ∀ a : ↥(Lᶜ), a ≠ u → A.g a = f a := by
  classical
  obtain ⟨r,rp⟩ := incoming
  have ⟨fp,pv⟩ := ordinary_of_retained_incoming v f zone rp
  have up : u ≠ p := fun e => fp (e ▸ uv)
  obtain ⟨s,_,ps,unique⟩ := sibling_color_obstruction (by omega) ih pat tree host tour two P p
    siblings v f fi zone ⟨r,rp⟩ bad
  have pq : G.Adj (f p) q := (unique q can).symm ▸ ps
  obtain ⟨g,gi,ag,ret⟩ := VirtualSource.repair tour v q can.1 f fi zone can.2
  have agree (a : ↥(Lᶜ)) (au : a ≠ u) : g a = f a := by
    have av : f a ≠ v := fun e => au (fi (e.trans uv.symm))
    simpa [replace,av] using ag a
  have gp := agree p up.symm
  let B := coreImage (fun a => g a)
  let R := (insert v B)ᶜ
  have vFree : v ∉ B := by
    intro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    exact (ret a).1 eq
  have size : B.card = n-2 := by
    rw [show B = univ.image (fun a => g a) from rfl,card_image_of_injective _ gi,card_univ,
      Fintype.card_coe,card_compl,pat,two]
  have room : R.card = n-1 := by
    rw [show R = (insert v B)ᶜ from rfl,card_compl,host,card_insert_of_notMem vFree,size]
    omega
  have parentPivot : G.Adj (g p) v := gp.symm ▸ pv
  have toParent (t : V) (ht : t ∈ R) : G.Adj t (g p) := by
    have outside : t ≠ v ∧ t ∉ B := by simpa only [R,mem_compl,mem_insert,not_or] using ht
    have ne : t ≠ g p := fun e => outside.2 (e.symm ▸ mem_image_of_mem (fun a => g a) (mem_univ p))
    apply (tour.2 _ _ ne).mpr
    intro pt
    have sub : ({t,v} : Finset V) ⊆ out G.Adj Bᶜ (g p) :=
      insert_subset (mem_filter.mpr ⟨mem_compl.mpr outside.2,pt⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_compl.mpr vFree,parentPivot⟩))
    have enough := card_le_card sub
    rw [card_pair outside.1] at enough
    have few := ThreeLeafPin.few_free P p siblings g gi bad
    change #(out G.Adj Bᶜ (g p)) < L.card at few
    omega
  refine ⟨⟨q,R,g,gi,by simpa [replace,uv] using ag u,?_,fun a => (ret a).1,
    can.1,parentPivot,gp.symm ▸ pq,rfl,room,toParent⟩,rfl,agree⟩
  intro a au
  rw [agree a au]
  exact (zone a).resolve_left (fun e => au (fi (e.trans uv.symm)))

omit [Fintype V] [DecidableRel D.Adj] [DecidableRel G.Adj] in
/-- Repair works at any unused position that dominates the retained children. -/
private theorem repair_at_unused (f : ThreeLeafPin.Copy D L (virtual G v))
    (fi : Function.Injective f) (t : V) (fresh : ∀ a, f a ≠ t)
    (wins : ∀ a b : ↥(Lᶜ), f a = v → D.Adj a.val b.val → G.Adj t (f b)) :
    ∃ g : ThreeLeafPin.Copy D L G, Function.Injective g ∧ ∀ a, g a = replace v t (f a) := by
  let g : ThreeLeafPin.Copy D L G := ⟨fun a => replace v t (f a),by
    intro a b ab
    have edge : f b ≠ v ∧ (f a = v ∨ G.Adj (f a) (f b)) := f.map_adj' ab
    by_cases av : f a = v
    · simpa [replace,av,edge.1] using wins a b av ab
    · simpa [replace,av,edge.1] using edge.2.resolve_left av⟩
  refine ⟨g,?_,fun _ => rfl⟩
  intro a b eq
  change replace v t (f a) = replace v t (f b) at eq
  by_cases av : f a = v <;> by_cases bv : f b = v <;>
    simp only [replace,av,bv,if_true,if_false] at eq
  · exact fi (av.trans bv.symm)
  · exact (fresh b eq.symm).elim
  · exact (fresh a eq).elim
  · exact fi eq

/-- The retained children of the virtual source jointly beat every unused
ordinary vertex in a counterexample with sibling sink leaves. -/
theorem children_cover_unused_ordinary (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (incoming : ∃ r : ↥(Lᶜ), D.Adj r.val p.val) (bad : ¬ Embeds D G)
    (f : ThreeLeafPin.Copy D L (virtual G v)) (fi : Function.Injective f) (uv : f u = v)
    (zone : ∀ a, f a = v ∨ G.Adj (f a) v) (t : V) (tv : G.Adj t v) (fresh : ∀ a, f a ≠ t) :
    ∃ b : ↥(Lᶜ), D.Adj u.val b.val ∧ G.Adj (f b) t := by
  classical
  by_contra! miss
  have wins (a b : ↥(Lᶜ)) (av : f a = v) (ab : D.Adj a.val b.val) : G.Adj t (f b) :=
    (tour.2 _ _ (fresh b).symm).mpr (miss b (fi (av.trans uv.symm) ▸ ab))
  obtain ⟨q,vq,pq,_⟩ := sibling_color_obstruction (by omega) ih pat tree host tour two P p
    siblings v f fi zone incoming bad
  obtain ⟨g,gi,agree⟩ := repair_at_unused f fi t fresh wins
  have inside (a : ↥(Lᶜ)) : G.Adj (g a) v := by
    rw [agree]
    by_cases av : f a = v
    · simpa [replace,av] using tv
    · simpa [replace,av] using (zone a).resolve_left av
  obtain ⟨r,rp⟩ := incoming
  have fp := (ordinary_of_retained_incoming v f zone rp).1
  have gp : g p = f p := by simp [agree,replace,fp]
  have noPivot : v ∉ coreImage (fun a => g a) := by
    intro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    exact tour.1 v (eq ▸ inside a)
  have vq' : v ≠ q := fun e => tour.1 q (e ▸ vq)
  have noColor : q ∉ coreImage (fun a => g a) := by
    intro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    exact (tour.2 _ _ vq').mp vq (eq ▸ inside a)
  have sub : ({v,q} : Finset V) ⊆ out G.Adj (coreImage (fun a => g a))ᶜ (g p) :=
    insert_subset (mem_filter.mpr ⟨mem_compl.mpr noPivot,inside p⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_compl.mpr noColor,gp.symm ▸ pq⟩))
  have enough := card_le_card sub
  rw [card_pair vq'] at enough
  have few := ThreeLeafPin.few_free P p siblings g gi bad
  omega

/-- For a small incoming branch, a two-child source forces the two image
masks to cover all colors, because a common missing color would repair the
source and allow relocation of the branch. -/
theorem binary_children_cover_quartet (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true) (bad : ¬ Embeds D G)
    (f : ThreeLeafPin.Copy D L (virtual G v)) (fi : Function.Injective f) (uv : f u = v)
    (zone : ∀ a, f a = v ∨ G.Adj (f a) v)
    (uy : D.Adj u.val y.val) (uz : D.Adj u.val z.val)
    (binary : ∀ b : ↥(Lᶜ), D.Adj u.val b.val → b = y ∨ b = z)
    (C : Finset W) (sub : C ⊆ Lᶜ) (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b = p) ∧ ¬ D.Adj b.val a.val)
    (room : C.card ≤ (n+2)/2) :
    let Q := out G.Adj univ v
    out G.Adj Q (f y) ∪ out G.Adj Q (f z) = Q := by
  classical
  let Q := out G.Adj univ v
  obtain ⟨r,_,rp⟩ := RemoteBranch.attachment_vertex tree P siblings C sub uc pc cross
  apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
  intro q hq
  by_contra miss
  have vq : G.Adj v q := (mem_filter.mp hq).2
  have ne (b : ↥(Lᶜ)) (ub : D.Adj u.val b.val) : q ≠ f b := by
    have bv : f b ≠ v := (f.map_adj' ub).1
    exact fun e => (tour.2 _ _ bv).mp ((zone b).resolve_left bv) (e ▸ vq)
  have qy : G.Adj q (f y) := (tour.2 _ _ (ne y uy)).mpr fun yq =>
    miss (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hq,yq⟩)))
  have qz : G.Adj q (f z) := (tour.2 _ _ (ne z uz)).mpr fun zq =>
    miss (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hq,zq⟩)))
  have can : CanReplace v f q := ⟨vq,fun a b av ab => by
    rcases binary b (fi (av.trans uv.symm) ▸ ab) with rfl | rfl
    · exact qy
    · exact qz⟩
  obtain ⟨A,_,_⟩ := pool_from_compatible_color hn ih pat tree host tour two P siblings ⟨r,rp⟩
    bad f fi uv zone q can
  exact bad (RemoteBranch.restore_half_plus_one_from_pool hn ih pat tree tour two P siblings A
    C sub uc pc cross room)

/-- A proper union of the two color masks suffices to embed the full tree. -/
theorem embeds_of_binary_masks_proper (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (f : ThreeLeafPin.Copy D L (virtual G v)) (fi : Function.Injective f) (uv : f u = v)
    (zone : ∀ a, f a = v ∨ G.Adj (f a) v)
    (uy : D.Adj u.val y.val) (uz : D.Adj u.val z.val)
    (binary : ∀ b : ↥(Lᶜ), D.Adj u.val b.val → b = y ∨ b = z)
    (C : Finset W) (sub : C ⊆ Lᶜ) (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val)
    (room : C.card ≤ (n+2)/2)
    (proper : let Q := out G.Adj univ v; out G.Adj Q (f y) ∪ out G.Adj Q (f z) ≠ Q) :
    Embeds D G := by
  by_contra bad
  exact proper (binary_children_cover_quartet hn ih pat tree host tour two P siblings bad f fi uv
    zone uy uz binary C sub uc pc cross room)

omit [DecidableRel D.Adj] in
/-- All common ordinary predecessors of two distinct child images are used
by the copy. None can be the image of the virtual source or either child. -/
theorem common_ordinary_predecessors_le (hn : 5 ≤ n) (pat : Fintype.card W = n)
    (tour : G.IsTournament) (two : L.card = 2)
    (f : ThreeLeafPin.Copy D L (virtual G v)) (uv : f u = v)
    (uy : D.Adj u.val y.val) (uz : D.Adj u.val z.val) (yz : y ≠ z)
    (cover : ∀ w, G.Adj w v → (∀ a, f a ≠ w) → G.Adj (f y) w ∨ G.Adj (f z) w) :
    #((inc G.Adj (inc G.Adj univ v) (f y)) ∩ inc G.Adj univ (f z)) ≤ n-5 := by
  classical
  let B : Finset ↥(Lᶜ) := ((univ.erase u).erase y).erase z
  have yu : y ≠ u := fun e => (f.map_adj' uy).1 ((congrArg (fun a => f a) e).trans uv)
  have zu : z ≠ u := fun e => (f.map_adj' uz).1 ((congrArg (fun a => f a) e).trans uv)
  have yMem : y ∈ (univ : Finset ↥(Lᶜ)).erase u := by simp [yu]
  have zMem : z ∈ ((univ : Finset ↥(Lᶜ)).erase u).erase y := by simp [zu,yz.symm]
  have size : B.card = n-5 := by
    change #((((univ : Finset ↥(Lᶜ)).erase u).erase y).erase z) = n-5
    rw [card_erase_of_mem zMem,card_erase_of_mem yMem,card_erase_of_mem (mem_univ u),
      card_univ,Fintype.card_coe,card_compl,pat,two]
    omega
  have sub : (inc G.Adj (inc G.Adj univ v) (f y)) ∩ inc G.Adj univ (f z) ⊆ B.image f := by
    intro w hw
    have ⟨hy,hz⟩ := mem_inter.mp hw
    have wv := (mem_filter.mp (mem_filter.mp hy).1).2
    have wy := (mem_filter.mp hy).2
    have wz := (mem_filter.mp hz).2
    obtain ⟨a,eq⟩ : ∃ a, f a = w := by
      by_contra! miss
      have flip (x : V) (wx : G.Adj w x) : ¬ G.Adj x w :=
        (tour.2 w x (fun e => tour.1 x (e ▸ wx))).mp wx
      exact (cover w wv miss).elim (flip _ wy) (flip _ wz)
    have au : a ≠ u := fun e => tour.1 v ((eq.symm.trans ((congrArg (fun b => f b) e).trans uv)) ▸ wv)
    have ay : a ≠ y := fun e => tour.1 (f y) ((eq.symm.trans (congrArg (fun b => f b) e)) ▸ wy)
    have az : a ≠ z := fun e => tour.1 (f z) ((eq.symm.trans (congrArg (fun b => f b) e)) ▸ wz)
    exact mem_image.mpr ⟨a,by simp [B,au,ay,az],eq⟩
  exact (card_le_card sub).trans ((card_image_le).trans_eq size)

/-- For every specified ordinary vertex, the same prescribed binary copy
has a quartet-covering pair with an arc to that omitted vertex and at most
n-5 common ordinary predecessors. -/
theorem prescribed_binary_pair (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true) (bad : ¬ Embeds D G)
    (four : #(out G.Adj univ v) = 4) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val)
    (uy : D.Adj u.val y.val) (uz : D.Adj u.val z.val) (yz : y ≠ z)
    (binary : ∀ b : ↥(Lᶜ), D.Adj u.val b.val → b = y ∨ b = z)
    (C : Finset W) (sub : C ⊆ Lᶜ) (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b = p) ∧ ¬ D.Adj b.val a.val)
    (room : C.card ≤ (n+2)/2) (t : V) (tv : G.Adj t v) :
    ∃ f : ThreeLeafPin.Copy D L (virtual G v), Function.Injective f ∧ f u = v ∧
      (∀ a, f a = v ∨ G.Adj (f a) v) ∧ (∀ a, f a ≠ t) ∧
      (let Q := out G.Adj univ v; out G.Adj Q (f y) ∪ out G.Adj Q (f z) = Q) ∧
      (∀ w, G.Adj w v → (∀ a, f a ≠ w) → G.Adj (f y) w ∨ G.Adj (f z) w) ∧
      #((inc G.Adj (inc G.Adj univ v) (f y)) ∩ inc G.Adj univ (f z)) ≤ n-5 := by
  obtain ⟨f,fi,uv,zone,fresh⟩ := PrescribedCut.copy_at_source hn ih pat tree host tour two v
    four.le u source t (fun e => tour.1 v (e ▸ tv))
  obtain ⟨r,_,rp⟩ := RemoteBranch.attachment_vertex tree P siblings C sub uc pc cross
  have cover (w : V) (wv : G.Adj w v) (outside : ∀ a, f a ≠ w) :
      G.Adj (f y) w ∨ G.Adj (f z) w := by
    obtain ⟨b,ub,bw⟩ := children_cover_unused_ordinary hn ih pat tree host tour two P siblings ⟨r,rp⟩
      bad f fi uv zone w wv outside
    rcases binary b ub with rfl | rfl
    · exact Or.inl bw
    · exact Or.inr bw
  exact ⟨f,fi,uv,zone,fresh,
    binary_children_cover_quartet hn ih pat tree host tour two P siblings bad f fi uv zone
      uy uz binary C sub uc pc cross room,
    cover,common_ordinary_predecessors_le hn pat tour two f uv uy uz yz cover⟩

#print axioms pool_from_compatible_color
#print axioms repair_at_unused
#print axioms children_cover_unused_ordinary
#print axioms binary_children_cover_quartet
#print axioms embeds_of_binary_masks_proper
#print axioms common_ordinary_predecessors_le
#print axioms prescribed_binary_pair

end SumnerLowDegree.BinarySource
