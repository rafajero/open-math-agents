import Half
/- L05 extension. The same-side parents cannot all use one another
as slots: for any n of them, one loses at most (n-1)/2 internal slots. -/
namespace BurrP1.Twin.Loads
open Finset SimpleGraph JointEdge Half
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)
variable {m r s t k : ℕ}

def active (d : Fin t → Fin r ⊕ Fin s) (side : Bool) :=
  ((univ.filter fun z => (d z).isLeft = side).image d).card

include orient in
theorem fill {a b : ℕ} (d : Fin t → Fin r ⊕ Fin s) (ok : Deep A r s a b)
    (cost : (t ≤ a ∧ t ≤ b) ∨
      ((univ.filter fun z => (d z).isLeft).card ≤ a + active d true / 2 ∧ t ≤ b) ∨
      (t ≤ a ∧ (univ.filter fun z => (d z).isRight).card ≤ b + active d false / 2)) :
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
  have same (S : Finset (Fin t)) : (S.image w).card = (S.image d).card := by
    have eq : w = (fun i => c (.inr i)) ∘ d := rfl
    rw [eq, ← image_image]
    exact card_image_of_injective _ (fun _ _ h => Sum.inr.inj (inj h))
  have xp : (X.image w).card = active d true := same X
  have yq : (Y.image w).card = active d false := by
    rw [same];unfold active
    have eq : Y = univ.filter fun z => (d z).isLeft = false := by
      ext i; cases h : d i <;> simp [Y,h]
    rw [eq]
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion L).card := by
    by_cases nz : J.Nonempty
    · have ct : J.card ≤ t := by simpa using card_le_univ J
      have ls (K : Finset (Fin t)) (neK : K.Nonempty) (kj : K ⊆ J) (sub : K ⊆ X) :
          a+(K.image w).card/2 ≤ (J.biUnion L).card := by
        have subP : K.image w ⊆ P := (image_mono _ sub).trans (by intro i hi; obtain ⟨z,hz,rfl⟩ := mem_image.mp hi;exact (lx z hz).1)
        obtain ⟨z,hz,lim⟩ := saveSlots A orient (x:=x) (y:=y) ps qs subP
          (neK.image w) (fun i h => (left i h).2.2)
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        apply lim.trans;apply card_le_card
        intro l hl
        exact mem_biUnion.mpr ⟨i,kj hi,by rw [(lx i (sub hi)).2]; exact hl⟩
      have rs (K : Finset (Fin t)) (neK : K.Nonempty) (kj : K ⊆ J) (sub : K ⊆ Y) :
          b+(K.image w).card/2 ≤ (J.biUnion L).card := by
        have subQ : K.image w ⊆ Q := (image_mono _ sub).trans (by intro i hi; obtain ⟨z,hz,rfl⟩ := mem_image.mp hi;exact (ry z hz).1)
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
        rw [xp] at upper
        have ub := card_le_card (image_mono w jx)
        rw [xp] at ub
        have := ls J nz Subset.rfl jx
        change (t ≤ a ∧ t ≤ b) ∨ (X.card ≤ a + active d true / 2 ∧ t ≤ b) ∨ (t ≤ a ∧ Y.card ≤ b + active d false / 2) at cost
        omega
      by_cases jy : J ⊆ Y
      · have upper := loadCount w J Y jy
        rw [yq] at upper
        have ub := card_le_card (image_mono w jy)
        rw [yq] at ub
        have := rs J nz Subset.rfl jy
        change (t ≤ a ∧ t ≤ b) ∨ (X.card ≤ a + active d true / 2 ∧ t ≤ b) ∨ (t ≤ a ∧ Y.card ≤ b + active d false / 2) at cost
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
theorem loadBound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (e : Fin k ≃ Shape r s t)
    (shape : ∀ i j, T.Adj i j → Link d (e i) (e j))
    (pos : 0 < r+s) (extra : ℕ) (room : r+s ≤ t+extra)
    (hr : r ≤ extra + (univ.filter fun z => (d z).isRight).card + active d true / 2)
    (hs : s ≤ extra + (univ.filter fun z => (d z).isLeft).card + active d false / 2)
    (chi : ((2*k-2+2*extra : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have sz : k = 2+(r+s)+t := by simpa [Shape,Base] using Fintype.card_congr e
  let M := t+extra+r+s
  have tot : (univ.filter fun z => (d z).isLeft).card +
      (univ.filter fun z => (d z).isRight).card = t := by
    have eq : (univ.filter fun z => (d z).isRight) = univ.filter fun z => ¬(d z).isLeft := by
      ext z;cases h : d z <;> simp [h]
    rw [eq]
    simpa using card_filter_add_card_filter_not (s:= (univ : Finset (Fin t))) (fun z => (d z).isLeft)
  obtain ⟨E,o,sub,eq⟩ := orientHost D
  have ch : ((2*M+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*M+2 = 2*k-2+2*extra by unfold M;omega];exact chi
  obtain ⟨U,x,hx,y,hy,xy,alt⟩ := jointEdge E.Adj o pos (by unfold M;omega) ch
  suffices ∃ f : Shape r s t → V, Function.Injective f ∧ ∀ i j, Link d i j → E.Adj (f i) (f j) by
    obtain ⟨f,fi,fe⟩ := this
    exact ⟨f ∘ e,fi.comp e.injective,fun i j h => sub _ _ (fe _ _ (shape i j h))⟩
  rcases alt with h|h|h
  · have l := h.1.trans_le (card_le_card (filter_subset _ _))
    have j := h.2.trans_le (card_le_card (filter_subset _ _))
    exact fill E.Adj o d (deepPack E.Adj (Z:=U) (r:=r) (s:=s) (a:=t+extra) (b:=t+extra) xy l j
      (.inr (.inr ⟨rfl,h⟩))) (.inl ⟨by omega,by omega⟩)
  · rw [show M-r = t+extra-r+r+s by unfold M;omega] at h
    exact fill E.Adj o d (deepPack E.Adj (Z:=U) (r:=r) (s:=s) (a:=t+extra-r) (b:=t+extra) xy h.1
      (lt_of_le_of_lt (Nat.le_add_left _ _) h.2) (.inr (.inl h.2))) (.inr (.inl ⟨by omega,by omega⟩))
  · rw [show M-s = t+extra-s+r+s by unfold M;omega] at h
    exact fill E.Adj o d (deepPack E.Adj (Z:=U) (r:=r) (s:=s) (a:=t+extra) (b:=t+extra-s) xy
      (lt_of_le_of_lt (Nat.le_add_right _ _) h.1) h.2 (.inl h.1)) (.inr (.inr ⟨by omega,by omega⟩))
/-- Extra pairs of colours needed by this sufficient criterion.
No surjectivity is required. -/
def gap (d : Fin t → Fin r ⊕ Fin s) :=
  max (r+s-t) (max (r - ((univ.filter fun z => (d z).isRight).card + active d true / 2))
    (s - ((univ.filter fun z => (d z).isLeft).card + active d false / 2)))

omit [DecidableEq V] in
theorem gapBound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (e : Fin k ≃ Shape r s t)
    (shape : ∀ i j, T.Adj i j → Link d (e i) (e j)) (pos : 0 < r+s)
    (chi : ((2*k-2+2*gap d : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  apply loadBound D T d e shape pos (gap d) _ _ _ chi <;> unfold gap <;> omega

omit [DecidableEq V] in
theorem exactBound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (e : Fin k ≃ Shape r s t)
    (shape : ∀ i j, T.Adj i j → Link d (e i) (e j)) (pos : 0 < r+s)
    (zero : gap d = 0)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T :=
  gapBound D T d e shape pos (by simpa [zero] using chi)
#print axioms fill
#print axioms loadBound
#print axioms gapBound
#print axioms exactBound
end BurrP1.Twin.Loads
