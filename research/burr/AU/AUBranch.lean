import AUPalette
namespace BurrP1.Twin.Spine.Secure
open Tariff (lowFee)
open Ascent Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}

variable {f h : V → ℕ} {x y : V}
omit [DecidableEq V] in
theorem properTint (ori : ∀ x y,A x y → ¬A y x) (peak : DownCut.Peak A r a m r f)
    (pos : 1≤r) (arm : 1≤a) (lv : Level A f a h) (no : ¬∃ x y w, Promising A f r a x y w)
    (e : A x y) (px : 0<f x) (py : 0<f y) : tint f h r a x ≠ tint f h r a y := by
  have ne : x≠y := by rintro rfl;exact ori _ _ e e
  have lx := (lv x).1
  have ly := (lv y).1
  have diff : f x≠f y := by
    by_cases l : f x≤r
    · exact peak.1.low _ _ e px l
    exact DownCut.breakTie A peak le_rfl e ne (by omega)
  intro eq
  by_cases both : r<f x ∧ r<f y
  · unfold tint at eq;rw [if_pos both.1,if_pos both.2] at eq
    by_cases d : h x=a
    · rw [if_pos d] at eq
      have d' : h y=a := by split at eq <;> omega
      rw [if_pos d'] at eq
      rcases lt_or_ge (f x) (f y) with l|l
      · have := different l (gap A peak.1 pos no lv both.1 d d' l e);omega
      have u := step A peak.1 pos no lv d both.2 (by omega) e
      have := different (a:=a) (show f y<f x by omega) (by omega);omega
    rw [if_neg d] at eq
    have u : h x=h y := by split at eq <;> omega
    rcases lt_or_ge (f y) (f x) with l|l
    · have := ascend A lv e l;omega
    have := Terminal.shallowStrict A lv (DownCut.forceWalk A peak le_rfl e ne both.1 l) (by omega) ne;omega
  unfold tint at eq;split_ifs at eq <;> omega

#print axioms properTint
end BurrP1.Twin.Spine.Secure
namespace BurrP1.Twin.Spine.Secure
open Tariff (lowFee)
open Ascent Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}

omit [DecidableEq V] [DecidableRel A] in
theorem dyeBounds {b : V → ℕ} (gb : Good A f h r a (Core f h r a) b) (arm : 2≤a)
    (lv : Level A f a h) (hx : r<f x) : r≤dye f h b r a x ∧ dye f h b r a x<r+2*a := by
  have l := (lv x).1
  unfold dye;rw [if_pos hx]
  split
  next d => have := (ceiling A gb hx d).1;split <;> omega
  omega
#print axioms dyeBounds

omit [DecidableEq V] in
theorem properDye {b : V → ℕ} (gb : Good A f h r a (Core f h r a) b)
    (ori : ∀ x y,A x y → ¬A y x) (peak : DownCut.Peak A r a m r f) (pos : 1≤r)
    (arm : 2≤a) (lv : Level A f a h) (no : ¬∃ x y w, Promising A f r a x y w)
    (e : A x y) (px : 0<f x) (py : 0<f y) : dye f h b r a x ≠ dye f h b r a y := by
  have u := properTint A ori peak pos (by omega) lv no e px py
  have lx := (lv x).1
  have ly := (lv y).1
  intro eq
  by_cases hx : r<f x
  · by_cases hy : r<f y
    · unfold dye at eq;rw [if_pos hx,if_pos hy] at eq
      by_cases dx : h x=a
      · rw [if_pos dx] at eq
        by_cases dy : h y=a
        · rw [if_pos dy] at eq
          have mx : x∈Core f h r a := mem_filter.mpr ⟨mem_univ _,hx,dx⟩
          have my : y∈Core f h r a := mem_filter.mpr ⟨mem_univ _,hy,dy⟩
          have bn : b x≠b y := by
            rcases lt_trichotomy (f x) (f y) with lt|lt|lt
            · exact gb.2 _ mx _ my lt (.inl e)
            · exact False.elim (DownCut.breakTie A peak le_rfl e (by rintro rfl;exact ori _ _ e e) hx lt)
            exact (gb.2 _ my _ mx lt (.inr e)).symm
          split_ifs at eq <;> omega
        rw [if_neg dy] at eq
        have xj := (ceiling A gb hx dx).2 (by split at eq <;> omega)
        have := isolated A ori peak pos arm lv no ⟨hx,dx⟩ xj hy (.inl e)
        split at eq <;> omega
      rw [if_neg dx] at eq
      by_cases dy : h y=a
      · rw [if_pos dy] at eq
        have yj := (ceiling A gb hy dy).2 (by split at eq <;> omega)
        have := isolated A ori peak pos arm lv no ⟨hy,dy⟩ yj hx (.inr e)
        split at eq <;> omega
      rw [if_neg dy] at eq
      exact u (by simpa only [tint,if_pos hx,if_pos hy,if_neg dx,if_neg dy] using eq)
    have := dyeBounds A gb arm lv hx
    rw [show dye f h b r a y=f y-1 from if_neg hy] at eq;omega
  rw [show dye f h b r a x=f x-1 from if_neg hx] at eq
  by_cases hy : r<f y
  · have := dyeBounds A gb arm lv hy;omega
  exact u (by simpa only [tint,dye,if_neg hx,if_neg hy] using eq)
#print axioms properDye

set_option maxHeartbeats 5500000 in
theorem branch (ori : ∀ x y, A x y → ¬ A y x) (pos : 4≤r) (arm : 2≤a)
    (budget : r+2*a≤2*m)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ f, DownCut.Stage A r a m r f ∧ ∃ x y w, Promising A f r a x y w := by
  obtain ⟨f,peak⟩ := DownCut.peakAt A ori r a m r le_rfl
  have ok := peak.1
  refine ⟨f,ok,?_⟩
  by_contra no
  let M := Mark f
  let B := univ \ M
  obtain ⟨h,lv⟩ := levels A f a
  obtain ⟨color,gcol⟩ := palette A peak (by omega) arm lv no (Core f h r a)
    (fun x hx => (mem_filter.mp hx).2)
  let p (x : V) : Fin (2*m+1) :=
    ⟨dye f h color r a x,by
      by_cases hx : r<f x
      · have := dyeBounds A gcol arm lv hx;omega
      unfold dye;rw [if_neg hx];omega⟩
  have proper : ∀ x∈M, ∀ y∈M, (fromRel A).Adj x y → p x≠p y := by
    intro x hx y hy e eq
    have u := (mem_filter.mp hx).2
    have v := (mem_filter.mp hy).2
    have t := congrArg Fin.val eq
    rcases ((fromRel_adj _ _ _).mp e).2 with l|l
    · exact properDye A gcol ori peak (by omega) arm lv no l u v t
    exact properDye A gcol ori peak (by omega) arm lv no l v u t.symm
  let O := out A M
  let top := fun x => (O x).sup f
  let q := fun x => min r (top x)
  let spill := fun x => inc A (M ∩ pool f (q x)) x
  let exc := fun x => O x ∪ inc A (Rich.Low f (q x)) x
  -- Charge the colors of all spill vertices together with the exceptions.
  have cost (x) (hx : x∈B) :
      2*(inc A B x).card + (∅ : Finset V).card + ((exc x ∪ spill x).image p).card ≤ 2*m := by
    rw [card_empty]
    have z : f x=0 := Nat.eq_zero_of_not_pos fun a => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,a⟩)
    have calc1 :
        2*(inc A (pool f (q x)) x).card+TightStage.cost A f r a (q x) x ≤
          2*m+(inc A (High f (q x)) x).card ∨
        (q x=r ∧ 2*(inc A (pool f (q x)) x).card+r+2*a ≤
          2*m+2*(inc A (High f (q x)) x).card) := by
      have arc (p : 0<q x) : ∃ y, A x y ∧ f y=top x := by
        have ne : (O x).Nonempty := by
          by_contra h
          simp [q,top,not_nonempty_iff_eq_empty.mp h] at p
        obtain ⟨y,hy,h⟩ := (O x).exists_max_image f ne
        exact ⟨y,(mem_filter.mp hy).2,le_antisymm (le_sup hy) (Finset.sup_le h)⟩
      by_cases b : q x<r
      · left
        apply ok.fee x z (q x) b
        intro p
        have eq : q x=top x := by unfold q at *;omega
        rw [eq];exact arc p
      have eq : q x=r := by unfold q at *;omega
      rw [eq]
      apply DownCut.enroll A ori peak z le_rfl
      intro pr
      obtain ⟨y,e,h⟩ := arc (by omega)
      exact ⟨y,e,by unfold q at eq;omega⟩
    have sub : inc A (High f (q x)) x ⊆ spill x := by
      intro v hv
      obtain ⟨g,e⟩ := mem_filter.mp hv
      have vv := (mem_filter.mp g).2
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
        mem_filter.mpr ⟨mem_univ _,.inr vv⟩⟩,e⟩
    have paid := card_le_card sub
    have dis : Disjoint (inc A B x) (spill x) :=
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_filter.mp a).1).2
        (mem_inter.mp (mem_filter.mp b).1).1
    have sub : inc A B x ∪ spill x ⊆ inc A (pool f (q x)) x := by
      apply union_subset
      · apply filter_subset_filter
        intro v hv
        have u : ¬0<f v := fun a => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,a⟩)
        exact mem_filter.mpr ⟨mem_univ _,.inl (by omega)⟩
      exact filter_subset_filter _ inter_subset_right
    have tot := card_le_card sub
    rw [card_union_of_disjoint dis] at tot
    rcases calc1 with simple | ⟨_,double⟩
    case inr =>
      have cap : ((exc x ∪ spill x).image p).card ≤ r+2*a := by
        apply smallImage
        intro v _
        change dye f h color r a v < r+2*a
        by_cases hv : r<f v
        · exact (dyeBounds A gcol arm lv hv).2
        unfold dye
        rw [if_neg hv]
        omega
      omega
    have cap : ((exc x ∪ spill x).image p).card ≤ ((exc x).image p).card+(spill x).card := by
      rw [image_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have small (v) (hv : v∈exc x) : 0<f v ∧ f v ≤ top x := by
      rcases mem_union.mp hv with a|a
      · exact ⟨(mem_filter.mp (mem_filter.mp a).1).2,le_sup a⟩
      have b := (mem_filter.mp (mem_filter.mp a).1).2
      dsimp only [q] at b
      omega

    suffices fee : ((exc x).image p).card ≤ TightStage.cost A f r a (q x) x by omega
    by_cases sm : top x<r
    · rw [show q x=top x by unfold q;omega]
      simp only [TightStage.cost,if_neg sm.ne]
      apply le_min
      · apply smallImage
        intro v k
        have := small v k
        dsimp [p,dye];split_ifs <;> omega
      let low := out A (Rich.Low f (top x)) x
      have sub : (exc x).image p ⊆ low.image p ∪ (inc A (Rich.Low f (top x)) x).image p := by
        intro u hu
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        have hlow : v ∈ Rich.Low f (top x) := mem_filter.mpr ⟨mem_univ _,small v hv⟩
        rcases mem_union.mp hv with k|k
        · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨hlow,(mem_filter.mp k).2⟩))
        exact mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨hlow,(mem_filter.mp k).2⟩))
      have few : (low.image p).card ≤ (low.image f).card := by
        apply card_le_card_of_injOn (fun t => t.val+1)
        · intro t ht
          obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
          have k := (mem_filter.mp (mem_filter.mp hv).1).2
          exact mem_image.mpr ⟨v,hv,by dsimp [p,dye];split <;> omega⟩
        intro u _ v _ e;apply Fin.ext;dsimp at e;omega
      exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add few card_image_le))
    let Y := (exc x).filter fun v => r<f v
    have subY : Y ⊆ out A (High f r) x := by
      intro v hv
      obtain ⟨u,b⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,?_⟩
      rcases mem_union.mp u with e|e
      · exact (mem_filter.mp e).2
      have := (mem_filter.mp (mem_filter.mp e).1).2
      dsimp only [q] at this
      omega
    have size : (Y.image p).card ≤ 2*a := by
      have sub' : (Y.image p).image Fin.val ⊆ Ico r (r+2*a) := by
        intro i hi
        obtain ⟨u,k,rfl⟩ := mem_image.mp hi
        obtain ⟨v,hv,rfl⟩ := mem_image.mp k
        have b := (mem_filter.mp hv).2
        exact mem_Ico.mpr (dyeBounds A gcol arm lv b)
      have t := card_le_card sub'
      rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at t
      omega
    have part : (exc x).image p ⊆ (Y.image p) ∪ (((exc x) \ Y).image p) := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      by_cases h : v∈Y
      · exact mem_union_left _ (mem_image_of_mem _ h)
      exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hv,h⟩))
    have l : (((exc x) \ Y).image p).card ≤ r := by
      apply smallImage
      intro v hv
      obtain ⟨hv,nv⟩ := mem_sdiff.mp hv
      have : f v ≤ r := le_of_not_gt fun u => nv (mem_filter.mpr ⟨hv,u⟩)
      have := small v hv;dsimp [p,dye];split_ifs <;> omega
    have ll : (((exc x) \ Y).image p).card ≤ lowFee A f r x := by
      let low := out A (Rich.Low f r) x
      have sub : ((exc x) \ Y).image p ⊆ low.image p ∪ (inc A (Rich.Low f r) x).image p := by
        intro u hu
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        obtain ⟨hv,nv⟩ := mem_sdiff.mp hv
        have le : f v ≤ r := le_of_not_gt fun u => nv (mem_filter.mpr ⟨hv,u⟩)
        have hlow : v ∈ Rich.Low f r := mem_filter.mpr ⟨mem_univ _,(small v hv).1,le⟩
        rcases mem_union.mp hv with k|k
        · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨hlow,(mem_filter.mp k).2⟩))
        exact mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨hlow,(mem_filter.mp k).2⟩))
      have few : (low.image p).card ≤ (low.image f).card := by
        apply card_le_card_of_injOn (fun t => t.val+1)
        · intro t ht
          obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
          have k := (mem_filter.mp (mem_filter.mp hv).1).2
          exact mem_image.mpr ⟨v,hv,by dsimp [p,dye];split <;> omega⟩
        intro u _ v _ e;apply Fin.ext;dsimp at e;omega
      exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add few card_image_le))
    have := (card_le_card part).trans (card_union_le _ _)
    have yl := card_image_le (f:=p) (s:=Y) |>.trans (card_le_card subY)

    have price : (Y.image p).card ≤ charge A (High f r) x a := by
      apply Finset.le_inf'
      intro b hb
      have ba : b≤a := Nat.le_of_lt_succ (mem_range.mp hb)
      let Z := Y.filter fun v => h v<b
      have few : (Z.image p).card ≤ b := by
        have subz : (Z.image p).image Fin.val ⊆ Ico r (r+b) := by
          intro i hi
          obtain ⟨u,k,rfl⟩ := mem_image.mp hi
          obtain ⟨v,hv,rfl⟩ := mem_image.mp k
          obtain ⟨vY,l⟩ := mem_filter.mp hv
          have big := (mem_filter.mp vY).2
          apply mem_Ico.mpr
          dsimp [p,dye];split_ifs <;> omega
        have t := card_le_card subz
        rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at t
        omega
      have join : Y.image p ⊆ Z.image p ∪ (exits A (High f r) x b).image p := by
        intro u hu
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        by_cases l : h v<b
        · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hv,l⟩))
        apply mem_union_right;apply mem_image_of_mem
        obtain ⟨q,cq⟩ := (lv v).2.1
        refine mem_filter.mpr ⟨subY hv,q,cq.root,fun i hi => cq.link i (by omega),?_,?_⟩
        · intro i hi
          have big := (mem_filter.mp hv).2
          have high : r<f (q i) := by
            by_cases g : i=0
            · rw [g,cq.root];exact big
            have := cq.rise 0 i (by omega) (by omega)
            rw [cq.root] at this;omega
          exact ⟨mem_filter.mpr ⟨mem_univ _,high⟩,by intro e;rw [e] at high;omega⟩
        exact fun i j ij hj eq => (cq.rise i j ij (by omega)).ne (congrArg f eq)
      have h1 := (card_le_card join).trans (card_union_le _ _)
      have h2 := card_image_le (f:=p) (s:=exits A (High f r) x b)
      omega
    rw [show q x=r by unfold q;omega]
    simp only [TightStage.cost,Tariff.fee,if_true];omega
  obtain ⟨g,_,pg⟩ := biPaint (fromRel A) (m:=m) (B:=B) (F:=M)
    (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2) (inc A B) (fun _ => ∅) (fun x => exc x ∪ spill x) p cost
    (by
      intro x hx y hy e
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact .inr (.inl (mem_filter.mpr ⟨hx,a⟩))
      exact .inl (mem_filter.mpr ⟨hy,a⟩))
    (by
      intro x hx y hy e
      right
      right
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy,a⟩))
      by_cases b : q x < f y
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hy,mem_filter.mpr ⟨mem_univ _,.inr b⟩⟩,a⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp hy).2,by omega⟩,a⟩)))
    proper
  have all (x) : x ∈ B ∪ M := by by_cases h : x∈M <;> simp [B,h]
  have col : (fromRel A).Colorable (2*m+1) :=
    ⟨Coloring.mk g (fun {x y} e => pg _ (all x) _ (all y) e)⟩
  have : 2*m+2 ≤ 2*m+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega
#print axioms branch

end BurrP1.Twin.Spine.Secure
