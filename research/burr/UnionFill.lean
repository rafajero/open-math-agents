import UnionPlan
namespace BurrP1.Twin.Eleven
open Finset SimpleGraph JointEdge Half
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open BurrP1.Twin.One
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)
variable {m r s t k : ℕ}

variable {i j : ℕ}

include orient in
theorem available {a l : ℕ} {P U B L : Finset V} (free : Free A (m-r+1) P)
    (size : P.card = r) (load : a < t) (total : m = t+l)
    (used : B.card ≤ l+2) (pb : P ⊆ B) (up : U ⊆ P) (ne : U.Nonempty)
    (reach : ∀ z ∈ U, inc A univ z \ B ⊆ L) :
    a+U.card ≤ L.card+P.card ∧ (High A m P → t ≤ L.card) := by
  have sub : bag A U ⊆ B ∪ L := by
    intro v hv
    obtain ⟨z,hz,b⟩ := mem_biUnion.mp hv
    rcases mem_insert.mp b with e|e
    · exact mem_union_left _ (e.symm ▸ pb (up hz))
    by_cases vb : v ∈ B
    · exact mem_union_left _ vb
    exact mem_union_right _ (reach z hz (mem_sdiff.mpr ⟨e,vb⟩))
  have u := (card_le_card sub).trans (card_union_le _ _)
  have f := free U up ne
  refine ⟨by omega,?_⟩
  intro hi
  obtain ⟨z,hz⟩ := ne
  have s := card_le_card (inside A hz)
  rw [sizeBox A orient] at s
  have := hi z (up hz)
  omega

set_option maxHeartbeats 1600000 in
include orient in
theorem fillUnion {a b : ℕ} (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (ax : (univ.filter fun z => (d z).isLeft).card = a)
    (byy : (univ.filter fun z => (d z).isRight).card = b)
    (hr : 0 < r) (hs : 0 < s)
    (ok : JointReady A (t+r+s+i+j) r s i j) :
    ∃ f : Tree r s t i j → V, Function.Injective f ∧ ∀ u v, Edge d u v → A (f u) (f v) := by
  classical
  obtain ⟨x,y,P,Q,I,F,xy,ps,qs,dis,left,right,ol,orr,eitherHigh,ci,cf,dif,dc,il,fr⟩ := ok
  let R := I ∪ F
  have rr : R.card ≤ i+j := by rw [← ci,← cf];exact card_union_le _ _
  let B := coreSet x y P Q ∪ R
  let u := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans ps)).symm
  let v := (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans qs)).symm
  let c : Base r s → V := Sum.elim (fun i => if i=0 then x else y)
    (Sum.elim (fun i => (u i).val) (fun j => (v j).val))
  have px (i) : (u i).val ≠ x := by
    have a := (left _ (u i).property).2
    intro e; rw [e] at a; exact orient _ _ a a
  have py (i) := (left _ (u i).property).1
  have qx (j) := (right _ (v j).property).1
  have qy (j) : (v j).val ≠ y := by
    have a := (right _ (v j).property).2
    intro e; rw [e] at a; exact orient _ _ a a
  have pq (i j) : (u i).val ≠ (v j).val := fun e =>
    Finset.disjoint_left.mp dis (u i).property (e.symm ▸ (v j).property)
  have ne : x ≠ y := by rintro rfl; exact orient _ _ xy xy
  have inj : Function.Injective c := by
    rintro (i | (i | i)) (j | (j | j))
    · fin_cases i <;> fin_cases j <;> simp [c,ne,ne.symm]
    · fin_cases i <;> simp [c,(px j).symm,(py j).symm]
    · fin_cases i <;> simp [c,(qx j).symm,(qy j).symm]
    · fin_cases j <;> simp [c,px,py]
    · intro e; rw [u.injective (Subtype.ext (show (u i).val = (u j).val from e))]
    · exact fun e => (pq i j e).elim
    · fin_cases j <;> simp [c,qx,qy]
    · exact fun e => (pq j i e.symm).elim
    · intro e; rw [v.injective (Subtype.ext (show (v i).val = (v j).val from e))]
  have inB (i) : c i ∈ coreSet x y P Q := by
    rcases i with i|(i|i)
    · fin_cases i <;> simp [c,coreSet]
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union.mpr (.inl (u i).property)))))
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union.mpr (.inr (v i).property)))))
  let W : Fin r ⊕ Fin s → Finset V := Sum.elim (fun i => inc A univ (u i).val)
    (fun j => out A univ (v j).val)
  let L (z) := W (d z) \ B
  let w (z) := Sum.elim (fun i => (u i).val) (fun j => (v j).val) (d z)
  let X := univ.filter fun z => (d z).isLeft
  let Y := univ.filter fun z => (d z).isRight
  have tot : X.card + Y.card = t := by
    have eq : Y = univ.filter fun z => ¬(d z).isLeft := by
      ext z;cases h : d z <;> simp [Y,h]
    rw [eq]
    simpa using card_filter_add_card_filter_not (s:= (univ : Finset (Fin t))) (fun z => (d z).isLeft)
  have lx (z) (hz : z ∈ X) : w z ∈ P ∧ L z = inc A univ (w z) \ B := by
    have h := (mem_filter.mp hz).2
    cases e : d z with
    | inl i => exact ⟨by simpa only [w,e,Sum.elim_inl] using (u i).property,by simp [L,W,w,e]⟩
    | inr j => simp [e] at h
  have ry (z) (hz : z ∈ Y) : w z ∈ Q ∧ L z = out A univ (w z) \ B := by
    have h := (mem_filter.mp hz).2
    cases e : d z with
    | inr j => exact ⟨by simpa only [w,e,Sum.elim_inr] using (v j).property,by simp [L,W,w,e]⟩
    | inl i => simp [e] at h
  have xp : X.image w = P := by
    apply Subset.antisymm
    · intro i hi;obtain ⟨z,hz,rfl⟩ := mem_image.mp hi;exact (lx _ hz).1
    intro i hi
    obtain ⟨j,hj⟩ := u.surjective ⟨i,hi⟩
    obtain ⟨z,hz⟩ := onto (.inl j)
    exact mem_image.mpr ⟨z,by simp [X,hz],by simp [w,hz,hj]⟩
  have yq : Y.image w = Q := by
    apply Subset.antisymm
    · intro i hi;obtain ⟨z,hz,rfl⟩ := mem_image.mp hi;exact (ry _ hz).1
    intro i hi
    obtain ⟨j,hj⟩ := v.surjective ⟨i,hi⟩
    obtain ⟨z,hz⟩ := onto (.inr j)
    exact mem_image.mpr ⟨z,by simp [Y,hz],by simp [w,hz,hj]⟩
  change X.card = a at ax
  change Y.card = b at byy
  have used : B.card ≤ r+s+i+j+2 := by
    have u := card_union_le (coreSet x y P Q) R
    have v := card_union_le P Q
    have z := card_insert_le x (insert y (P ∪ Q))
    have w := card_insert_le y (P ∪ Q)
    unfold B coreSet
    unfold coreSet at u
    omega
  have pa : r ≤ a := by rw [← ax,← ps,← xp];exact card_image_le
  have pb : s ≤ b := by rw [← byy,← qs,← yq];exact card_image_le
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion L).card := by
    by_cases nz : J.Nonempty
    · have ct : J.card ≤ t := by simpa using card_le_univ J
      have ls (K : Finset (Fin t)) (neK : K.Nonempty) (kj : K ⊆ J) (sub : K ⊆ X) :
          a+(K.image w).card ≤ (J.biUnion L).card+P.card ∧
          (High A (t+r+s+i+j) P → t ≤ (J.biUnion L).card) := by
        have subP : K.image w ⊆ P := (image_mono _ sub).trans (by intro i hi; obtain ⟨z,hz,rfl⟩ := mem_image.mp hi;exact (lx z hz).1)
        refine available A orient ol ps (by omega) (by omega) used ?_ subP (neK.image w) ?_
        · intro z hz
          exact mem_union_left _ (mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union.mpr (.inl hz))))))
        intro z hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        intro v hv
        exact mem_biUnion.mpr ⟨u,kj hu,by rw [(lx u (sub hu)).2];exact hv⟩
      have rs (K : Finset (Fin t)) (neK : K.Nonempty) (kj : K ⊆ J) (sub : K ⊆ Y) :
          b+(K.image w).card ≤ (J.biUnion L).card+Q.card ∧
          (High (fun u v => A v u) (t+r+s+i+j) Q → t ≤ (J.biUnion L).card) := by
        have subQ : K.image w ⊆ Q := (image_mono _ sub).trans (by intro i hi; obtain ⟨z,hz,rfl⟩ := mem_image.mp hi;exact (ry z hz).1)
        refine available (fun u v => A v u) (fun u v => orient v u) orr qs (by omega) (by omega) used ?_ subQ (neK.image w) ?_
        · intro z hz
          exact mem_union_left _ (mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union.mpr (.inr hz))))))
        intro z hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        intro v hv
        exact mem_biUnion.mpr ⟨u,kj hu,by rw [(ry u (sub hu)).2];exact hv⟩
      by_cases jx : J ⊆ X
      · have upper := loadCount w J X jx
        rw [xp] at upper
        have ub := card_le_card (image_mono w jx)
        rw [xp] at ub
        have := ls J nz Subset.rfl jx
        omega
      by_cases jy : J ⊆ Y
      · have upper := loadCount w J Y jy
        rw [yq] at upper
        have ub := card_le_card (image_mono w jy)
        rw [yq] at ub
        have := rs J nz Subset.rfl jy
        omega
      obtain ⟨i,hi,ix⟩ := Finset.not_subset.mp jx
      obtain ⟨j,hj,jy⟩ := Finset.not_subset.mp jy
      have iy : i ∈ Y := by cases e : d i <;> simp [X,Y,e] at ix ⊢
      have jx : j ∈ X := by cases e : d j <;> simp [X,Y,e] at jy ⊢
      have l := ls {j} (singleton_nonempty _) (singleton_subset_iff.mpr hj) (singleton_subset_iff.mpr jx)
      have q := rs {i} (singleton_nonempty _) (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr iy)
      rcases eitherHigh with hi|hi
      · exact ct.trans (l.2 hi)
      exact ct.trans (q.2 hi)
    simp [not_nonempty_iff_eq_empty.mp nz]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have apart (z i) : g z ≠ c i := fun h => (mem_sdiff.mp (gl z)).2 (h.symm ▸ mem_union.mpr (.inl (inB i)))
  let f := Sum.elim c g
  have fi : Function.Injective f := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (inj eq)
    · exact (apart j i (Eq.symm eq)).elim
    · exact (apart i j eq).elim
    · exact congrArg Sum.inr (gi eq)
  have fe : ∀ u v, Link d u v → A (f u) (f v) := by
    rintro ((i | (i|i))|i) ((j | (j|j))|j) h <;> simp only [Link] at h
    · obtain ⟨rfl,rfl⟩ := h; exact xy
    · subst i; exact (left _ (u j).property).2
    · subst j; exact (right _ (v i).property).2
    · have a := (mem_sdiff.mp (gl j)).1
      rw [h] at a
      exact (mem_filter.mp a).2
    · have a := (mem_sdiff.mp (gl i)).1
      rw [h] at a
      exact (mem_filter.mp a).2


  let α := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans ci)).symm
  let β := (Fintype.equivFinOfCardEq ((Fintype.card_coe F).trans cf)).symm
  let h : Fin i ⊕ Fin j → V := Sum.elim (fun z => (α z).val) (fun z => (β z).val)
  have sep (p q) : f p ≠ h q := by
    have hr : h q ∈ R := by
      cases q with
      | inl z => exact mem_union.mpr (.inl (α z).property)
      | inr z => exact mem_union.mpr (.inr (β z).property)
    intro e
    rw [← e] at hr
    cases p with
    | inl z => exact Finset.disjoint_left.mp dc hr (inB z)
    | inr z => exact (mem_sdiff.mp (gl z)).2 (mem_union.mpr (.inr hr))
  have hj : Function.Injective h := by
    have nj (u v) : (α u).val ≠ (β v).val := fun e =>
      Finset.disjoint_left.mp dif (α u).property (e.symm ▸ (β v).property)
    rintro (u|u) (v|v) e
    · exact congrArg Sum.inl (α.injective (Subtype.ext e))
    · exact (nj u v e).elim
    · exact (nj v u e.symm).elim
    exact congrArg Sum.inr (β.injective (Subtype.ext e))
  refine ⟨Sum.elim f h,?_,?_⟩
  · rintro (u|u) (v|v) e
    · exact congrArg Sum.inl (fi e)
    · exact (sep u v e).elim
    · exact (sep v u e.symm).elim
    exact congrArg Sum.inr (hj e)
  rintro (u|(u|u)) (v|(v|v)) e <;> simp only [Edge] at e
  · exact fe u v e
  · subst u;exact il _ (α v).property
  subst v;exact fr _ (β u).property
#print axioms available
#print axioms fillUnion
end BurrP1.Twin.Eleven
