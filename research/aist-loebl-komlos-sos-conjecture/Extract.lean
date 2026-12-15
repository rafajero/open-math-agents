import Contacts

/-!
# LKS-10. Extracting a dense part from a partially embedded tree

@rafajero with Codex. The leaf swap and the counting argument are from
§3 of the written linear-bound proof.
-/

open SimpleGraph Finset LKS_H2

namespace LKS.Extract

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}

/-- Interchange the images of a leaf and a position other than its
parent, provided all the altered edges will hold. -/
theorem swap_leaf {P : Finset (Fin (k+1))} (g : PartEmb T G P)
    {v w y : Fin (k+1)} (hv : v ∈ P) (hy : y ∈ P)
    (vw : T.Adj v w) (yw : y ≠ w)
    (leaf : ∀ i ∈ P, T.Adj v i → i = w)
    (toParent : G.Adj (g.toFun y) (g.toFun w))
    (toNeighbors : ∀ i ∈ P, T.Adj y i → G.Adj (g.toFun v) (g.toFun i)) :
    ∃ h : PartEmb T G P, P.image h.toFun = P.image g.toFun ∧
      h.toFun v = g.toFun y ∧ h.toFun y = g.toFun v ∧
      ∀ i, i ≠ v → i ≠ y → h.toFun i = g.toFun i := by
  let s := Equiv.swap v y
  have sv : s v = y := Equiv.swap_apply_left v y
  have sy : s y = v := Equiv.swap_apply_right v y
  have fixed (i) (iv : i ≠ v) (iy : i ≠ y) : s i = i := Equiv.swap_apply_of_ne_of_ne iv iy
  have closed (i) (hi : i ∈ P) : s i ∈ P := by
    by_cases iv : i = v
    · rwa [iv,sv]
    by_cases iy : i = y
    · rwa [iy,sy]
    rwa [fixed i iv iy]
  have atLeaf (i) (hi : i ∈ P) (vi : T.Adj v i) : G.Adj (g.toFun (s v)) (g.toFun (s i)) := by
    rwa [leaf i hi vi,sv,fixed w vw.ne.symm yw.symm]
  have atOther (i) (hi : i ∈ P) (yi : T.Adj y i) : G.Adj (g.toFun (s y)) (g.toFun (s i)) := by
    have iv : i ≠ v := by
      intro eq
      subst i
      exact yw (leaf y hy yi.symm)
    rw [sy,fixed i iv yi.ne.symm]
    exact toNeighbors i hi yi
  let h : PartEmb T G P :=
    { toFun := fun i => g.toFun (s i)
      injOn := fun a ha b hb eq => s.injective (g.injOn (closed a ha) (closed b hb) eq)
      mapAdj := by
        intro a ha b hb ab
        by_cases av : a = v
        · subst a
          exact atLeaf b hb ab
        by_cases ay : a = y
        · subst a
          exact atOther b hb ab
        by_cases bv : b = v
        · subst b
          exact (atLeaf a ha ab.symm).symm
        by_cases by' : b = y
        · subst b
          exact (atOther a ha ab.symm).symm
        rw [fixed a av ay,fixed b bv by']
        exact g.mapAdj a ha b hb ab }
  refine ⟨h,?_,congrArg g.toFun sv,congrArg g.toFun sy,fun i iv iy => congrArg g.toFun (fixed i iv iy)⟩
  ext z
  constructor
  · rintro hz
    obtain ⟨i,hi,eq⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨s i,closed i hi,eq⟩
  · rintro hz
    obtain ⟨i,hi,eq⟩ := mem_image.mp hz
    have twice : s (s i) = i := s.left_inv i
    exact mem_image.mpr ⟨s i,closed i hi,(congrArg g.toFun twice).trans eq⟩

variable [DecidableRel G.Adj]

/-- Members of `F` other than `z` that are not adjacent to `z`. -/
def missed (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : Finset (Fin n)) (z : Fin n) :
    Finset (Fin n) :=
  (F.erase z).filter fun u => ¬ G.Adj z u

/-- A vertex of sufficiently large degree with few exits from `F`
can miss only a bounded number of other vertices in `F`. -/
theorem missed_of_few_exits {F X : Finset (Fin n)} (sub : F ⊆ X) {z : Fin n} (hz : z ∈ F)
    (b d : ℕ) (minimum : F.card+b-1-d ≤ degIn G X z)
    (exits : degIn G (X \ F) z < b) :
    (missed G F z).card ≤ d-1 := by
  have cross := degIn_sdiff_add G sub z
  have erased := card_erase_add_one hz
  have adj : (F.erase z).filter (G.Adj z) = F.filter (G.Adj z) := by
    ext u
    simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨⟨_,uF⟩,zu⟩ => ⟨uF,zu⟩,fun ⟨uF,zu⟩ => ⟨⟨zu.ne.symm,uF⟩,zu⟩⟩
  have inside : degIn G F z + (missed G F z).card = (F.erase z).card := by
    rw [degIn_eq_filter, ← adj]
    exact card_filter_add_card_filter_not (G.Adj z)
  omega

omit [DecidableRel G.Adj] in
/-- Injectivity bounds the number of positions mapping into a set. -/
theorem preimage_card_le {P : Finset (Fin (k+1))} (g : PartEmb T G P) (B : Finset (Fin n)) :
    (P.filter fun i => g.toFun i ∈ B).card ≤ B.card := by
  classical
  have inj : Set.InjOn g.toFun (↑(P.filter fun i => g.toFun i ∈ B) : Set (Fin (k+1))) :=
    g.injOn.mono (fun _ hi => (mem_filter.mp hi).1)
  rw [← card_image_of_injOn inj]
  exact card_le_card (by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hi).2)

/-- Include the original leaf and its parent and every position
admitting the leaf swap. These images form a large set of vertices
with few missing neighbors in the original image. -/
theorem dense_subset [DecidableRel T.Adj] {P : Finset (Fin (k+1))}
    (g : PartEmb T G P) {v w : Fin (k+1)} (hv : v ∈ P) (hw : w ∈ P)
    (vw : T.Adj v w) (leaf : ∀ i ∈ P, T.Adj v i → i = w)
    {X : Finset (Fin n)} (inside : P.image g.toFun ⊆ X) (b d leaves : ℕ)
    (minimum : ∀ z ∈ X, P.card+b-1-d ≤ degIn G X z)
    (leafExits : ∀ h : PartEmb T G P, P.image h.toFun ⊆ X →
      degIn G (X \ P.image h.toFun) (h.toFun v) < b)
    (parentExits : degIn G (X \ P.image g.toFun) (g.toFun w) < b)
    (degreeSum : ∀ Y ⊆ P, (∑ i ∈ Y, degIn T P i)+2 ≤ 2*Y.card+leaves) :
    ∃ E ⊆ P.image g.toFun, g.toFun v ∈ E ∧ g.toFun w ∈ E ∧
      P.card-E.card ≤ 3*(d-1)+leaves-2 ∧
      ∀ z ∈ E, (missed G (P.image g.toFun) z).card ≤ d-1 := by
  classical
  let F := P.image g.toFun
  have fCard : F.card = P.card := card_image_of_injOn g.injOn
  have few (z : Fin n) (zF : z ∈ F) (exits : degIn G (X \ F) z < b) :
      (missed G F z).card ≤ d-1 :=
    missed_of_few_exits inside zF b d (by rw [fCard]; exact minimum z (inside zF)) exits
  have vFew := few (g.toFun v) (mem_image_of_mem _ hv) (leafExits g inside)
  have wFew := few (g.toFun w) (mem_image_of_mem _ hw) parentExits
  let Bv := P.filter fun i => g.toFun i ∈ missed G F (g.toFun v)
  let Bw := P.filter fun i => g.toFun i ∈ missed G F (g.toFun w)
  have cv : Bv.card ≤ d-1 := (preimage_card_le g _).trans vFew
  have cw : Bw.card ≤ d-1 := (preimage_card_le g _).trans wFew
  let N := Bv.biUnion fun i => T.neighborFinset i ∩ P
  have cN : N.card+2 ≤ 2*Bv.card+leaves :=
    (Nat.add_le_add_right card_biUnion_le 2).trans (degreeSum Bv (filter_subset _ _))
  let Q := P.filter fun y => y = v ∨ y = w ∨
    (G.Adj (g.toFun y) (g.toFun w) ∧ ∀ i ∈ P, T.Adj y i → G.Adj (g.toFun v) (g.toFun i))
  have qP : Q ⊆ P := filter_subset _ _
  have omitBound : P \ Q ⊆ Bw ∪ N := by
    intro y hy
    obtain ⟨yp,yq⟩ := mem_sdiff.mp hy
    have yw : y ≠ w := fun e => yq (mem_filter.mpr ⟨yp,.inr (.inl e)⟩)
    by_cases adj : G.Adj (g.toFun y) (g.toFun w)
    · have bad : ∃ i ∈ P, T.Adj y i ∧ ¬ G.Adj (g.toFun v) (g.toFun i) := by
        by_contra! none
        exact yq (mem_filter.mpr ⟨yp,.inr (.inr ⟨adj,none⟩)⟩)
      obtain ⟨i,ip,yi,miss⟩ := bad
      have iv : i ≠ v := fun e => yw (leaf y yp (e ▸ yi).symm)
      have iB : i ∈ Bv :=
        mem_filter.mpr ⟨ip,mem_filter.mpr ⟨mem_erase.mpr
          ⟨fun e => iv (g.injOn ip hv e),mem_image_of_mem _ ip⟩,miss⟩⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,iB,mem_inter.mpr
        ⟨(T.mem_neighborFinset _ _).mpr yi.symm,yp⟩⟩)
    have yB : y ∈ Bw :=
      mem_filter.mpr ⟨yp,mem_filter.mpr ⟨mem_erase.mpr
        ⟨fun e => yw (g.injOn yp hw e),mem_image_of_mem _ yp⟩,fun e => adj e.symm⟩⟩
    exact mem_union_left _ yB
  let E := Q.image g.toFun
  have eF : E ⊆ F := image_mono g.toFun qP
  have eCard : E.card = Q.card := card_image_of_injOn (g.injOn.mono fun _ h => qP h)
  refine ⟨E,eF,mem_image_of_mem _ (mem_filter.mpr ⟨hv,.inl rfl⟩),
    mem_image_of_mem _ (mem_filter.mpr ⟨hw,.inr (.inl rfl)⟩),?_,?_⟩
  · have bound := (card_le_card omitBound).trans (card_union_le Bw N)
    rw [eCard, ← card_sdiff_of_subset qP]
    omega
  intro z hz
  obtain ⟨y,yq,rfl⟩ := mem_image.mp hz
  obtain ⟨yp,cases⟩ := mem_filter.mp yq
  rcases cases with rfl | rfl | ⟨adj,neighbors⟩
  · exact vFew
  · exact wFew
  have yw : y ≠ w := fun e => adj.ne (congrArg g.toFun e)
  obtain ⟨h,same,hv',_,_⟩ := swap_leaf g hv yp vw yw leaf adj neighbors
  apply few _ (mem_image_of_mem _ yp)
  simpa only [same,hv'] using leafExits h (by rwa [same])

end LKS.Extract
