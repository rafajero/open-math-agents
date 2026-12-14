import MixedSelect
/- An alternative accounting. No separate palette for the low-indegree
   part of X. Colour X before extending to the remaining vertices of Y. -/
namespace BurrP1.Twin.Thirteen
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {r s d e m R S : ℕ}

set_option maxHeartbeats 1600000 in
include ori in
theorem chooseSide (Z X Y F G : Finset V) (xy : Disjoint X Y)
    (z : Z = X ∪ Y) (strongX : X ⊆ F) (strongY : Y ⊆ G)
    (gh : Disjoint G (Weak A X R))
    (tg : ∀ x ∉ Weak A X R, x ∉ G → Thin A d s G x)
    (tf : ∀ x ∉ Weak (flip A) Y S, x ∉ F → Thin (flip A) e r F x)
    (pr : 0 < R) (ps : 0 < S)
    (cap : R+S+r+s ≤ m+1)
    (left : d+s ≤ m+1) (right : e+r+S ≤ m+1)
    (bad : ¬ Density.colours A Z (2*m+1)) :
    (∃ x ∈ X, R ≤ (inc A X x).card ∧ s ≤ (out A G x).card) ∨
    (∃ y ∈ Y, S ≤ (out A Y y).card ∧ r ≤ (inc A F y).card) := by
  by_contra! no
  let H := X.filter fun x => (inc A X x).card < R
  let K := Y.filter fun y => (out A Y y).card < S
  let M := (Y \ K) ∩ F
  let N := (X \ H) ∩ G
  let L := K ∪ (M ∪ N)
  have ky : K ⊆ Y := filter_subset _ _
  have mf : M ⊆ F := inter_subset_right
  have ng : N ⊆ G := inter_subset_right
  have mx : M ⊆ Y := Subset.trans inter_subset_left sdiff_subset
  have ny : N ⊆ X := Subset.trans inter_subset_left sdiff_subset
  have loX (x) (xx : x ∈ X) (h : x ∉ H) : (out A G x).card < s :=
    no.1 x xx (le_of_not_gt (fun q => h (mem_filter.mpr ⟨xx,q⟩)))
  have loY (y) (yy : y ∈ Y) (h : y ∉ K) : (inc A F y).card < r :=
    no.2 y yy (le_of_not_gt (fun q => h (mem_filter.mpr ⟨yy,q⟩)))
  obtain ⟨g,hg⟩ := cheap (flip A) K (r:=S) (fun y h =>
    lt_of_le_of_lt (card_le_card (filter_subset_filter _ ky)) (mem_filter.mp h).2)
  obtain ⟨w,hw⟩ := inner A (xy.symm.mono mx ny)
    (fun v h => lt_of_le_of_lt (card_le_card (filter_subset_filter _ mf))
      (loY v (mx h) (mem_sdiff.mp (mem_inter.mp h).1).2))
    (fun v h => lt_of_le_of_lt (card_le_card (filter_subset_filter _ ng))
      (loX v (ny h) (mem_sdiff.mp (mem_inter.mp h).1).2))
  have emp : Proper A ∅ (fun _ => (⟨0,by unfold dim;omega⟩ : Fin (dim 0))) := by
    intro x hx;exact (notMem_empty _ hx).elim
  obtain ⟨c,pc,kc,wc,_⟩ := combine A (a:=S) (b:=r+s+1) (c:=0) (m:=m)
    (by unfold dim;omega) (reverseProper A hg) hw emp (by
      apply Finset.disjoint_left.mpr
      intro x u v
      rcases mem_union.mp v with h|h
      · exact (mem_sdiff.mp (mem_inter.mp h).1).2 u
      exact disjoint_left.mp xy (ny h) (ky u))
  rw [union_empty] at pc
  have lc : (L.image c).card ≤ 2*(S+r+s) := by
    unfold L; rw [image_union]
    have := card_union_le (K.image c) ((M ∪ N).image c)
    unfold dim at kc wc;omega
  let B := X \ L
  let bill := fun x => if x ∈ H then inc A X x else Local A G x
  let spill := fun x => if x ∈ H then ∅ else Near A G x
  let exc := fun x => if x ∈ H then L else ∅
  have pb : ∃ g : V → Fin (2*m+1), (∀ x ∈ L, g x = c x) ∧ Proper A (B ∪ L) g := by
    apply biPaint (fromRel A) (B:=B) (F:=L)
      (Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)) bill spill exc c _ _ _ pc
    · intro x hx
      obtain ⟨h,b⟩ := mem_sdiff.mp hx
      unfold bill spill exc
      by_cases u : x ∈ H
      · simp [u]
        have := (mem_filter.mp u).2
        omega
      have ng' : x ∉ G := fun v => b (mem_union_right _
        (mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨h,u⟩,v⟩)))
      obtain ⟨v,t⟩ := tg x u ng'
      have := loX x h u
      have w := card_union_le (inc A G x) (out A G x)
      have c1 := card_sdiff_add_card_inter (inc A univ x) G
      have e1 : inc A G x = inc A univ x ∩ G := by ext t;simp [inc,and_comm]
      simp only [if_neg u,Near,Local,image_empty,card_empty]
      rw [e1] at w ⊢
      omega
    · intro x hx y hy arc
      have cnt (v w) (hw : w ∈ B) (z : A w v) : w ∈ bill v := by
        unfold bill;split
        · exact mem_filter.mpr ⟨(mem_sdiff.mp hw).1,z⟩
        obtain ⟨wx,wl⟩ := mem_sdiff.mp hw
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,z⟩,?_⟩
        intro wg
        have wh : w ∉ H := Finset.disjoint_left.mp gh wg
        exact wl (mem_union_right _ (mem_union_right _
          (mem_inter.mpr ⟨mem_sdiff.mpr ⟨wx,wh⟩,wg⟩)))
      rcases ((fromRel_adj _ _ _).mp arc).2 with t|t
      · exact .inr (.inl (cnt y x hx t))
      exact .inl (cnt x y hy t)
    intro x hx y b arc
    unfold bill spill exc
    by_cases u : x ∈ H
    · simp only [if_pos u];exact .inr (.inr b)
    have yg : y ∈ G := (mem_union.mp b).elim (fun t => strongY (ky t))
      (fun t => (mem_union.mp t).elim (fun v => strongY (mx v)) (fun v => ng v))
    simp only [if_neg u]
    exact .inr (.inl (close A yg arc))
  obtain ⟨g',ag,pg⟩ := pb
  have kc' : (K.image g').card ≤ dim S := by
    rw [show K.image g' = K.image c from image_congr (fun _ h => ag _ (mem_union_left _ h))]
    exact kc
  let P := B ∪ L
  let C := Z \ P
  have rest (x) (b : x ∈ C) : x ∈ Y ∧ x ∉ K ∧ x ∉ F := by
    obtain ⟨h,n⟩ := mem_sdiff.mp b
    have nl : x ∉ L := fun v => n (mem_union_right _ v)
    have nx : x ∉ X := fun t => n (mem_union_left _ (mem_sdiff.mpr ⟨t,nl⟩))
    have y := (mem_union.mp (show x ∈ X ∪ Y from z ▸ h)).resolve_left nx
    have k : x ∉ K := fun t => nl (mem_union_left _ t)
    exact ⟨y,k,fun v => nl (mem_union_right _ (mem_union_left _
      (mem_inter.mpr ⟨mem_sdiff.mpr ⟨y,k⟩,v⟩)))⟩
  refine (biPaint (fromRel A) (m:=m) (B:=C) (F:=P)
    (disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)) (Local (flip A) F)
    (Near (flip A) F) (fun _ => K) g' ?_ ?_ ?_ pg).elim ?_
  · intro x b
    obtain ⟨y,k,nf⟩ := rest x b
    exact account (flip A) (tf x k nf) right (loY x y k) g' kc' ps
  · intro x h y k arc
    rcases ((fromRel_adj _ _ _).mp arc).2 with t|t
    · exact .inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,t⟩,(rest y k).2.2⟩)
    exact .inr (.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,t⟩,(rest x h).2.2⟩))
  · intro x h y k arc
    right
    by_cases t : y ∈ K
    · exact .inr t
    have yf : y ∈ F := (mem_union.mp k).elim (fun v => strongX (mem_sdiff.mp v).1)
      (fun v => (mem_union.mp ((mem_union.mp v).resolve_left t)).elim
        (fun a => mf a) (fun a => strongX (ny a)))
    obtain ⟨u,v⟩ := (fromRel_adj _ _ _).mp arc
    exact .inl (close (flip A) yf ((fromRel_adj _ _ _).mpr ⟨u,v.symm⟩))
  intro j h
  obtain ⟨_,pj⟩ := h
  apply bad
  have sub : Z ⊆ C ∪ P := fun x h => by
    by_cases u : x ∈ P
    · exact mem_union_right _ u
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,u⟩)
  refine ⟨j,fun x a y b arc => pj x (sub a) y (sub b) ?_⟩
  exact (fromRel_adj _ _ _).mpr ⟨fun eq => by subst y;exact ori x x arc arc,.inl arc⟩

#print axioms chooseSide
end BurrP1.Twin.Thirteen
