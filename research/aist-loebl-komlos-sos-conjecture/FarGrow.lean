import Moving

/-!
# LKS-15. Embed through a cut with two return degrees

@rafajero with Codex. We first place the nonleaves of both colors. Only
afterwards do we decide which leaves need the cut, using the degrees of
the actual images of their parents. We use the parent map of LKS-01,
GrowCut (LKS-04), Frame (LKS-05), and the partial embeddings of @PhantasticUniverse
(R1.H2), including the Piguet–Stein leaf extension.
-/

open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Far
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Restore leaves at low parents in X, then all remaining leaves anywhere.
A counts both the possible occupants of X and the leaves needing X.
It need not be a color class. -/
theorem restore (ht : T.IsTree) {U A : Finset (Fin (k+1))} (ne : U.Nonempty)
    (f : PartEmb T G U) {X : Finset (Fin n)}
    (leaf : ∀ u ∈ U, ∀ w, w ∉ U → T.Adj u w → T.degree w ≤ 1)
    (used : ∀ u ∈ U, f.toFun u ∈ X → u ∈ A)
    (room : ∀ u ∈ U, ∀ w, w ∉ U → T.Adj u w → G.degree (f.toFun u) < k →
      w ∈ A ∧ A.card ≤ degIn G X (f.toFun u)) : Nonempty (T.Copy G) := by
  choose! p mem edge using GrowCut.stop ht ne leaf
  have uniq (w) (hw : w ∉ U) (y) (wy : T.Adj w y) : y = p w := by
    have d := leaf _ (mem w hw) w hw (edge w hw).symm
    rw [← card_neighborFinset_eq_degree] at d
    exact card_le_one.mp d _ ((T.mem_neighborFinset _ _).mpr wy)
      _ ((T.mem_neighborFinset _ _).mpr (edge w hw))
  let W := Uᶜ.filter fun w => G.degree (f.toFun (p w)) < k
  have out (w) (hw : w ∈ W) : w ∉ U := mem_compl.mp (mem_filter.mp hw).1
  have low (w) (hw : w ∈ W) :=
    room _ (mem w (out _ hw)) w (out _ hw) (edge w (out _ hw)).symm (mem_filter.mp hw).2
  have sub : W ⊆ A \ U := fun w hw => mem_sdiff.mpr ⟨(low w hw).1,out _ hw⟩
  have cap (w) (hw : w ∈ W) :
      W.card ≤ ((G.neighborFinset (f.toFun (p w)) ∩ X) \ U.image f.toFun).card := by
    let N := G.neighborFinset (f.toFun (p w)) ∩ X
    have cover : N ∩ U.image f.toFun ⊆ (A ∩ U).image f.toFun := by
      intro z hz
      obtain ⟨zn,zu⟩ := mem_inter.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp zu
      exact mem_image_of_mem _ (mem_inter.mpr ⟨used _ hi (mem_inter.mp zn).2,hi⟩)
    have blocked := (card_le_card cover).trans card_image_le
    have full : A.card ≤ N.card := (low w hw).2
    have := card_le_card sub
    have := card_sdiff_add_card_inter A U
    have := card_sdiff_add_card_inter N (U.image f.toFun)
    change W.card ≤ (N \ U.image f.toFun).card
    omega
  have indep (w) (hw : w ∈ W) (v) (hv : v ∈ W) (wv : T.Adj w v) : False :=
    out _ hv ((uniq w (out _ hw) v wv).symm ▸ mem w (out _ hw))
  obtain ⟨g,fixed,_⟩ := f.extendIndep W p X (disjoint_left.mpr out) indep
    (fun w hw => mem w (out _ hw)) (fun w hw v _ => uniq w (out _ hw) v) cap
  have rem (w) (hw : w ∉ U ∪ W) : w ∉ U := fun a => hw (mem_union_left _ a)
  refine g.extendLeaves p (fun w hw => mem_union_left _ (mem w (rem w hw)))
    (fun w hw => uniq w (rem w hw)) ?_
  intro w hw
  rw [fixed _ (mem w (rem w hw))]
  exact le_of_not_gt fun h => hw (mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr (rem w hw),h⟩))

/-- Place the nonleaves R and C in X and Y. High vertices of Y only
need enough neighbors in X for R, while low vertices must cover A. -/
theorem grow (ht : T.IsTree) {A C R : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (cdef : C = Aᶜ.filter fun x => 2 ≤ T.degree x)
    (rdef : R = A.filter fun x => 2 ≤ T.degree x) (rn : R.Nonempty)
    {X Y : Finset (Fin n)} (dis : Disjoint X Y) (xn : X.Nonempty)
    (high : ∀ x ∈ X, k ≤ G.degree x)
    (rows : ∀ x ∈ X, C.card ≤ degIn G Y x)
    (cols : ∀ y ∈ Y, R.card ≤ degIn G X y)
    (low : ∀ y ∈ Y, G.degree y < k → A.card ≤ degIn G X y) : Nonempty (T.Copy G) := by
  obtain ⟨r,rr⟩ := rn
  obtain ⟨x,hx⟩ := xn
  obtain ⟨p,pr,par⟩ := parents ht r
  have cr (i) : i ∈ R ↔ i ∈ A ∧ 2 ≤ T.degree i := by simp [rdef]
  have cc (i) : i ∈ C ↔ i ∉ A ∧ 2 ≤ T.degree i := by simp [cdef]
  let placed (i) (z) := (i ∈ R ∧ z ∈ X) ∨ (i ∈ C ∧ z ∈ Y)
  let P (U : Finset (Fin (k+1))) (f : PartEmb T G U) :=
    r ∈ U ∧ (∀ i ∈ U, p i ∈ U) ∧ ∀ i ∈ U, placed i (f.toFun i)
  let seed : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := by
      intro a h b g _
      exact (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := by
      intro a h b g ab
      exact (ab.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  have start : P {r} seed :=
    ⟨mem_singleton_self _,fun i hi => by rw [mem_singleton.mp hi,pr]; exact mem_singleton_self _,
      fun i hi => .inl ⟨(mem_singleton.mp hi).symm ▸ rr,hx⟩⟩
  obtain ⟨U,f,⟨ru,up,colors⟩,mx⟩ := Frame.best P seed start
  have xr (i) (hi : i ∈ U) (ix : f.toFun i ∈ X) : i ∈ R :=
    ((colors i hi).resolve_right fun h => disjoint_left.mp dis ix h.2).1
  have yc (i) (hi : i ∈ U) (iy : f.toFun i ∈ Y) : i ∈ C :=
    ((colors i hi).resolve_left fun h => disjoint_left.mp dis h.2 iy).1
  have leaf (u) (hu : u ∈ U) (w) (hw : w ∉ U) (uw : T.Adj u w) : T.degree w ≤ 1 := by
    by_contra! dw
    have pick : ∃ z, z ∉ U.image f.toFun ∧ G.Adj z (f.toFun u) ∧ placed w z := by
      rcases colors u hu with h|h
      · have wc := (cc w).mpr ⟨(part u w uw).mp ((cr u).mp h.1).1,dw⟩
        obtain ⟨z,zy,zu,adj⟩ := GrowCut.fresh f.toFun wc hw yc (rows _ h.2)
        exact ⟨z,zu,adj,.inr ⟨wc,zy⟩⟩
      have wr := (cr w).mpr ⟨(part w u uw.symm).mpr ((cc u).mp h.1).1,dw⟩
      obtain ⟨z,zx,zu,adj⟩ := GrowCut.fresh f.toFun wr hw xr (cols _ h.2)
      exact ⟨z,zu,adj,.inl ⟨wr,zx⟩⟩
    obtain ⟨z,zu,adj,ok⟩ := pick
    obtain ⟨g,gp,gw,fixed⟩ := Frame.attach par up f hu hw uw zu adj
    have bigger : P (insert w U) g := by
      refine ⟨mem_insert_of_mem ru,gp,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|a
      · rw [gw]; exact ok
      rw [fixed i a]
      exact colors i a
    have := mx _ g bigger
    rw [card_insert_of_notMem hw] at this
    omega
  refine restore ht ⟨r,ru⟩ f leaf (fun i hi ix => ((cr i).mp (xr i hi ix)).1) ?_
  intro u hu w _ uw small
  rcases colors u hu with h|h
  · exact (small.not_ge (high _ h.2)).elim
  exact ⟨(part w u uw.symm).mpr ((cc u).mp h.1).1,low _ h.2 small⟩

end LKS.Far
