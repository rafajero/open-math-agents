import JointEdge
import Orbit
/- L05 extension. The same-side parents cannot all use one another
as slots: for any n of them, one loses at most (n-1)/2 internal slots. -/
namespace BurrP1.Twin.Half
open Finset SimpleGraph JointEdge
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)
variable {m r s t k : ℕ}

include orient in
theorem saveSlots {x y : V} {P Q U : Finset V} {a : ℕ}
    (pc : P.card = r) (qc : Q.card = s) (sub : U ⊆ P) (ne : U.Nonempty)
    (hi : ∀ z ∈ P, a+r+s < (inc A univ z).card) :
    ∃ z ∈ U, a+U.card/2 ≤ (inc A univ z \ coreSet x y P Q).card := by
  have pick : ∃ z ∈ U, 2*(U.filter fun u => A u z).card < U.card := by
    by_contra! no
    have pay : ∀ z ∈ U, (U.card+1)/2 ≤
        (U.filter (BurrP1.Batch.arc (⟨A⟩ : Digraph V) false z)).card := by
      intro z hz
      have e : (U.card+1)/2 ≤ (U.filter fun u => A u z).card := by
        have := no z hz
        omega
      apply e.trans;apply card_le_card; intro i hi; exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    have := BurrP1.Batch.LocalMove.pressure (⟨A⟩ : Digraph V) false orient U ne pay
    omega
  obtain ⟨z,hz,h⟩ := pick
  let N := inc A univ z
  let C := coreSet x y P Q
  let I := U.filter fun u => A u z
  have cv : N ∩ C ⊆ insert x (insert y (((P \ U) ∪ I) ∪ Q)) := by
    intro i hi
    obtain ⟨n,c⟩ := mem_inter.mp hi
    rcases mem_insert.mp c with e|c
    · exact mem_insert.mpr (.inl e)
    apply mem_insert.mpr; right
    rcases mem_insert.mp c with e|c
    · exact mem_insert.mpr (.inl e)
    apply mem_insert.mpr; right
    apply mem_union.mpr
    rcases mem_union.mp c with p|q
    · left; apply mem_union.mpr
      by_cases u : i ∈ U
      · exact .inr (mem_filter.mpr ⟨u,(mem_filter.mp n).2⟩)
      exact .inl (mem_sdiff.mpr ⟨p,u⟩)
    exact .inr q
  have := (card_le_card cv).trans (card_insert_le _ _)
  have := card_insert_le y (((P \ U) ∪ I) ∪ Q)
  have := card_union_le ((P \ U) ∪ I) Q
  have := card_union_le (P \ U) I
  have := card_sdiff_of_subset sub
  have := card_le_card sub
  have := card_sdiff_add_card_inter N C
  have lo : a+r+s < N.card := hi z (sub hz)
  change 2*I.card < U.card at h
  refine ⟨z,hz,?_⟩
  change a+U.card/2 ≤ (N \ C).card
  omega

def Deep (r s a b : ℕ) :=
  ∃ x y, A x y ∧ ∃ P Q : Finset V, P.card = r ∧ Q.card = s ∧ Disjoint P Q ∧
    (∀ i ∈ P, i ≠ y ∧ A x i ∧ a+r+s < (inc A univ i).card) ∧
    (∀ j ∈ Q, j ≠ x ∧ A j y ∧ b+r+s < (out A univ j).card)


theorem deepPack {a b : ℕ} {x y : V} (e : A x y)
    (l : r < (listAt A Z (a+r+s) x).card)
    (j : s < (listAt (fun u v => A v u) Z (b+r+s) y).card)
    (extra : r+s < (listAt A Z (a+r+s) x).card ∨
      r+s < (listAt (fun u v => A v u) Z (b+r+s) y).card ∨
      (a=b ∧ r < (solo A Z (a+r+s) x).card ∧
        s < (solo (fun u v => A v u) Z (b+r+s) y).card)) :
    Deep A r s a b := by
  let B := fun u v => A v u
  let L := (listAt A Z (a+r+s) x).erase y
  let J := (listAt B Z (b+r+s) y).erase x
  have drop (T : Finset V) (u : V) : T.card ≤ (T.erase u).card + 1 := by
    by_cases h : u ∈ T
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  have dl : (listAt A Z (a+r+s) x).card ≤ L.card+1 := drop _ _
  have dj : (listAt B Z (b+r+s) y).card ≤ J.card+1 := drop _ _
  change s < (listAt B Z (b+r+s) y).card at j
  have big : r+s ≤ (L ∪ J).card := by
    rcases extra with u|u|u
    · exact le_trans (show r+s ≤ L.card by omega) (card_le_card subset_union_left)
    · change r+s < (listAt B Z (b+r+s) y).card at u
      exact le_trans (show r+s ≤ J.card by omega) (card_le_card subset_union_right)
    · obtain ⟨rfl,ls,js⟩ := u
      let L' := (solo A Z (a+r+s) x).erase y
      let J' := (solo B Z (a+r+s) y).erase x
      have subl : L' ⊆ L := erase_subset_erase _ (filter_subset _ _)
      have subj : J' ⊆ J := erase_subset_erase _ (filter_subset _ _)
      have dis : Disjoint L' J' := by
        apply Finset.disjoint_left.mpr
        intro z hz kz
        have le := (mem_filter.mp (mem_erase.mp hz).2).2
        have gt : a+r+s < (out A Z z).card := (mem_filter.mp (mem_erase.mp (subj kz)).2).2
        exact gt.not_ge le
      apply le_trans _ (card_le_card (union_subset_union subl subj))
      rw [card_union_of_disjoint dis]
      have u1 : (solo A Z (a+r+s) x).card ≤ L'.card+1 := drop _ _
      have u2 : (solo B Z (a+r+s) y).card ≤ J'.card+1 := drop _ _
      change s < (solo B Z (a+r+s) y).card at js
      omega
  obtain ⟨P,pl,Q,qj,ps,qs,dis⟩ := BurrBoundary.allocate L J
    (show r ≤ L.card by omega) (show s ≤ J.card by omega) big
  have po (i) (v : i ∈ P) := (mem_filter.mp (mem_filter.mp (mem_erase.mp (pl v)).2).1).2
  have qi (i) (v : i ∈ Q) := (mem_filter.mp (mem_filter.mp (mem_erase.mp (qj v)).2).1).2
  refine ⟨x,y,e,P,Q,ps,qs,dis,?_,?_⟩
  · intro i v
    obtain ⟨ne,u⟩ := mem_erase.mp (pl v)
    have hi : a+r+s < (inc A univ i).card := (mem_filter.mp u).2.trans_le
      (card_le_card (filter_subset_filter _ (subset_univ _)))
    exact ⟨ne,po i v,hi⟩
  · intro i v
    obtain ⟨ne,u⟩ := mem_erase.mp (qj v)
    have hi : b+r+s < (out A univ i).card := (mem_filter.mp u).2.trans_le
      (card_le_card (filter_subset_filter _ (subset_univ _)))
    exact ⟨ne,qi i v,hi⟩

omit [Fintype V] in
theorem loadCount (w : Fin t → V) (J X : Finset (Fin t)) (sub : J ⊆ X) :
    J.card + (X.image w).card ≤ X.card + (J.image w).card := by
  have cov : X.image w ⊆ (X \ J).image w ∪ J.image w := by
    intro y hy
    obtain ⟨i,h,rfl⟩ := mem_image.mp hy
    by_cases k : i ∈ J
    · exact mem_union.mpr (.inr (mem_image_of_mem _ k))
    exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_sdiff.mpr ⟨h,k⟩)))
  have := (card_le_card cov).trans (card_union_le _ _)
  have bd : ((X \ J).image w).card ≤ (X \ J).card := card_image_le
  have := card_sdiff_of_subset sub
  have := card_le_card sub
  omega
include orient in
theorem fill {a b : ℕ} (d : Fin t → Fin r ⊕ Fin s) (ok : Deep A r s a b)
    (onto : Function.Surjective d)
    (cost : (a=t ∧ b=t) ∨
      (a=t-r ∧ b=t ∧ r ≤ 2*(univ.filter fun z => (d z).isRight).card) ∨
      (a=t ∧ b=t-s ∧ s ≤ 2*(univ.filter fun z => (d z).isLeft).card)) :
    ∃ f : Shape r s t → V, Function.Injective f ∧ ∀ i j, Link d i j → A (f i) (f j) := by
  classical
  obtain ⟨x,y,xy,P,Q,ps,qs,dis,left,right⟩ := ok
  let B := coreSet x y P Q
  let u := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans ps)).symm
  let v := (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans qs)).symm
  let c : Base r s → V := Sum.elim (fun i => if i=0 then x else y)
    (Sum.elim (fun i => (u i).val) (fun j => (v j).val))
  have px (i) : (u i).val ≠ x := by
    have a := (left _ (u i).property).2.1
    intro e; rw [e] at a; exact orient _ _ a a
  have py (i) := (left _ (u i).property).1
  have qx (j) := (right _ (v j).property).1
  have qy (j) : (v j).val ≠ y := by
    have a := (right _ (v j).property).2.1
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
  have inB (i) : c i ∈ B := by
    rcases i with i|(i|i)
    · fin_cases i <;> simp [c,B,coreSet]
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
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion L).card := by
    by_cases nz : J.Nonempty
    · have ct : J.card ≤ t := by simpa using card_le_univ J
      have ls (K : Finset (Fin t)) (neK : K.Nonempty) (kj : K ⊆ J) (sub : K ⊆ X) :
          a+(K.image w).card/2 ≤ (J.biUnion L).card := by
        have subP : K.image w ⊆ P := by rw [← xp];exact image_mono _ sub
        obtain ⟨z,hz,lim⟩ := saveSlots A orient (x:=x) (y:=y) ps qs subP
          (neK.image w) (fun i h => (left i h).2.2)
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        apply lim.trans;apply card_le_card
        intro l hl
        exact mem_biUnion.mpr ⟨i,kj hi,by rw [(lx i (sub hi)).2]; exact hl⟩
      have rs (K : Finset (Fin t)) (neK : K.Nonempty) (kj : K ⊆ J) (sub : K ⊆ Y) :
          b+(K.image w).card/2 ≤ (J.biUnion L).card := by
        have subQ : K.image w ⊆ Q := by rw [← yq];exact image_mono _ sub
        obtain ⟨z,hz,lim⟩ := saveSlots (fun i j => A j i) (fun i j => orient j i)
          (x:=y) (y:=x) (a:=b) qs ps subQ (neK.image w) (fun i h => by
            rw [Nat.add_right_comm];exact (right i h).2.2)
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        rw [flipCore] at lim
        apply lim.trans;apply card_le_card
        intro l hl
        exact mem_biUnion.mpr ⟨i,kj hi,by rw [(ry i (sub hi)).2]; exact hl⟩
      by_cases jx : J ⊆ X
      · have upper := loadCount w J X jx
        rw [xp,ps] at upper
        have ub := card_le_card (image_mono w jx)
        rw [xp,ps] at ub
        have := ls J nz Subset.rfl jx
        change (a=t ∧ b=t) ∨ (a=t-r ∧ b=t ∧ r ≤ 2*Y.card) ∨ (a=t ∧ b=t-s ∧ s ≤ 2*X.card) at cost
        omega
      by_cases jy : J ⊆ Y
      · have upper := loadCount w J Y jy
        rw [yq,qs] at upper
        have ub := card_le_card (image_mono w jy)
        rw [yq,qs] at ub
        have := rs J nz Subset.rfl jy
        change (a=t ∧ b=t) ∨ (a=t-r ∧ b=t ∧ r ≤ 2*Y.card) ∨ (a=t ∧ b=t-s ∧ s ≤ 2*X.card) at cost
        omega
      obtain ⟨i,hi,ix⟩ := Finset.not_subset.mp jx
      obtain ⟨j,hj,jy⟩ := Finset.not_subset.mp jy
      have iy : i ∈ Y := by cases e : d i <;> simp [X,Y,e] at ix ⊢
      have jx : j ∈ X := by cases e : d j <;> simp [X,Y,e] at jy ⊢
      have l := ls {j} (singleton_nonempty _) (singleton_subset_iff.mpr hj) (singleton_subset_iff.mpr jx)
      have q := rs {i} (singleton_nonempty _) (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr iy)
      rcases cost with c|c|c <;> omega
    simp [not_nonempty_iff_eq_empty.mp nz]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have apart (z i) : g z ≠ c i := fun h => (mem_sdiff.mp (gl z)).2 (h.symm ▸ inB i)
  refine ⟨Sum.elim c g,?_,?_⟩
  · rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (inj eq)
    · exact (apart j i (Eq.symm eq)).elim
    · exact (apart i j eq).elim
    · exact congrArg Sum.inr (gi eq)
  · rintro ((i | (i|i))|i) ((j | (j|j))|j) h <;> simp only [Link] at h
    · obtain ⟨rfl,rfl⟩ := h; exact xy
    · subst i; exact (left _ (u j).property).2.1
    · subst j; exact (right _ (v i).property).2.1
    · have a := (mem_sdiff.mp (gl j)).1
      rw [h] at a
      exact (mem_filter.mp a).2
    · have a := (mem_sdiff.mp (gl i)).1
      rw [h] at a
      exact (mem_filter.mp a).2


omit [DecidableEq V] in
theorem halfBound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (e : Fin k ≃ Shape r s t)
    (shape : ∀ i j, T.Adj i j → Link d (e i) (e j))
    (pos : 0 < r+s) (onto : Function.Surjective d)
    (hr : r ≤ 2*(univ.filter fun z => (d z).isRight).card)
    (hs : s ≤ 2*(univ.filter fun z => (d z).isLeft).card)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have sz : k = 2+(r+s)+t := by simpa [Shape,Base] using Fintype.card_congr e
  let M := t+r+s
  have count : r+s ≤ t := by simpa using Fintype.card_le_of_surjective d onto
  have room : 2*(r+s) ≤ M := by unfold M; omega
  obtain ⟨E,o,sub,eq⟩ := orientHost D
  have ch : ((2*M+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*M+2 = 2*k-2 by unfold M;omega];exact chi
  obtain ⟨U,x,hx,y,hy,xy,alt⟩ := jointEdge E.Adj o pos room ch
  suffices ∃ f : Shape r s t → V, Function.Injective f ∧ ∀ i j, Link d i j → E.Adj (f i) (f j) by
    obtain ⟨f,fi,fe⟩ := this
    exact ⟨f ∘ e,fi.comp e.injective,fun i j h => sub _ _ (fe _ _ (shape i j h))⟩
  rcases alt with h|h|h
  · have l := h.1.trans_le (card_le_card (filter_subset _ _))
    have j := h.2.trans_le (card_le_card (filter_subset _ _))
    exact fill E.Adj o d (deepPack E.Adj (Z:=U) (r:=r) (s:=s) (a:=t) (b:=t) xy l j
      (.inr (.inr ⟨rfl,h⟩))) onto (.inl ⟨rfl,rfl⟩)
  · rw [show M-r = t-r+r+s by omega] at h
    exact fill E.Adj o d (deepPack E.Adj (Z:=U) (r:=r) (s:=s) (a:=t-r) (b:=t) xy h.1
      (lt_of_le_of_lt (Nat.le_add_left _ _) h.2) (.inr (.inl h.2))) onto (.inr (.inl ⟨rfl,rfl,hr⟩))
  · rw [show M-s = t-s+r+s by omega] at h
    exact fill E.Adj o d (deepPack E.Adj (Z:=U) (r:=r) (s:=s) (a:=t) (b:=t-s) xy
      (lt_of_le_of_lt (Nat.le_add_right _ _) h.1) h.2 (.inl h.1)) onto (.inr (.inr ⟨rfl,rfl,hs⟩))
#print axioms saveSlots
#print axioms deepPack
#print axioms loadCount
#print axioms fill
#print axioms halfBound
end BurrP1.Twin.Half
