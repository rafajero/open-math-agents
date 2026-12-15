import AUFull
namespace BurrP1.Twin.Spine.Fresh
open Ascent Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}

/- F4. Fixed cut below the pivot. Adapted from ATChoice, ATCost and AUTip. -/
noncomputable def Fund (m r : ℕ) (f : V → ℕ) (x : V) :=
  ∃ t, t<r ∧ t<f x ∧ 2*m+1+Terminal.debit A f t x ≤ 2*(inc A (pool f t) x).card+t

structure Base (f : V → ℕ) (r : Fin c) (p : Fin c → V) (w : V) : Prop where
  inj : Function.Injective p
  sep : ∀ i, p i ≠ w
  path : ∀ i j, i.val+1=j.val → A (p j) (p i)
  br : A (p r) w
  wp : r.val ≤ f w
  positive : ∀ i, 0 < f (p i)
  strict : ∀ i j, i.val < j.val → f (p i) < f (p j)
  skip : ∀ i j, i.val+1<j.val → j.val<r.val → A (p j) (p i) → f (p i)<j.val
  wall : ∀ i, i.val+1<r.val → A (p r) (p i) → f (p i)<r.val
  low : ∀ i, i.val<r.val → f (p i) ≤ f w
variable {r : Fin c} {p : Fin c → V} {w : V} {f : V → ℕ}
  (ori : ∀ x y, A x y → ¬ A y x)
  (size : r.val+a+1=c) (tr : Base A f r p w) (budget : c+d=m+2)
set_option maxHeartbeats 5000000
omit [DecidableRel A] in
theorem choose (_ori : ∀ x y, A x y → ¬ A y x) {f : V → ℕ}
    (r : Fin c) (ok : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f)
    (size : r.val+a+1=c) (big : 4≤r.val) (_arm : 2≤a)
    (ex : ∃ x y w, Forked A f r.val a x y w) :
    ∃ p w, Base A f r p w := by
  let X := univ.filter fun x => ∃ y w, Forked A f r.val a x y w ∧ DownCut.Prefer A f r.val a x w
  obtain ⟨x₀,h₀⟩ := DownCut.eligible A ex
  obtain ⟨x,hx,pmin⟩ := X.exists_min_image f ⟨x₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  have rootMin (u v z) (hv : Forked A f r.val a u v z) (desc : f z<f u) : f x ≤ f u :=
    pmin _ (mem_filter.mpr ⟨mem_univ _,v,z,hv,.inl desc⟩)
  let Y := univ.filter fun y => ∃ w, Forked A f r.val a x y w ∧ DownCut.Prefer A f r.val a x w
  obtain ⟨y₁,h₁⟩ := (mem_filter.mp hx).2
  obtain ⟨y,hy,mn⟩ := Y.exists_min_image f ⟨y₁,mem_filter.mpr ⟨mem_univ _,h₁⟩⟩
  obtain ⟨w,⟨⟨xy,xw,yw,ry,fw,fx⟩,px,b,cb,miss⟩,pref⟩ := (mem_filter.mp hy).2
  have min' (v) (hv : Forked A f r.val a x v w) : f y≤f v :=
    mn _ (mem_filter.mpr ⟨mem_univ _,w,hv,pref⟩)
  let n := r.val-1
  have N : n+1=r.val := by unfold n;omega
  obtain ⟨q,qy,qr,st,qe,sk⟩ := AllCuts.precise A ok n y (by omega)
  let p (i : Fin c) := if i.val<r.val then q i.val else b (i.val-r.val)
  have er : p r=x := by simp [p,cb.root]
  have low (i : Fin c) (l : i.val<r.val) : p i=q i.val := if_pos l
  have high (i : Fin c) (l : r.val ≤ i.val) : p i=b (i.val-r.val) := if_neg (by omega)
  have diff (i : Fin c) (l : i.val<n) : f (p i)<f y := by
    rw [low i (by omega),← qy]
    exact st i.val n l le_rfl
  have up (i : Fin c) (l : i.val<r.val) : 0 < f (p i) ∧ f (p i) ≤ f y := by
    by_cases h : i.val=n
    · rw [low i l,h,qy];omega
    exact ⟨by rw [low i l];exact qr _ (by omega),(diff i (by omega)).le⟩
  have upper (i : Fin c) (l : r.val ≤ i.val) : f x≤f (p i) := by
    by_cases h : i=r
    · rw [h,er]
    have t := cb.rise 0 (i.val-r.val) (by omega) (by omega)
    rw [cb.root,← high i l] at t;omega
  have sep (i : Fin c) : p i ≠ w := by
    by_cases l : i.val<r.val
    · by_cases g : i.val=n
      · rw [low i l,g,qy];exact yw
      have := diff i (by omega)
      intro e;rw [e] at this;omega
    rw [high i (by omega)];exact miss _ (by omega)
  have path (i j : Fin c) (l : i.val+1=j.val) : A (p j) (p i) := by
    by_cases g : j=r
    · subst j;rw [er,low i (by omega),show i.val=n by omega,qy];exact xy
    by_cases u : j.val<r.val
    · rw [low i (by omega),low j u,← l]
      exact qe _ (by omega)
    rw [high i (by omega),high j (by omega),show j.val-r.val=i.val-r.val+1 by omega]
    exact cb.link _ (by omega)
  have strict (i j : Fin c) (lt : i.val<j.val) : f (p i)<f (p j) := by
    by_cases u : j.val<r.val
    · rw [low i (by omega),low j u];exact st _ _ lt (by omega)
    by_cases v : i.val<r.val
    · have := up i v;have := upper j (by omega);omega
    rw [high i (by omega),high j (by omega)]
    exact cb.rise _ _ (by omega) (by omega)
  have inj : Function.Injective p := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim ((strict _ _ h).ne (congrArg f eq))
    · exact Fin.ext h
    exact False.elim ((strict _ _ h).ne (congrArg f eq.symm))
  refine ⟨p,w,inj,sep,path,by rw [er];exact xw,by omega,?_,strict,?_,?_,?_⟩
  · intro i
    rcases lt_or_ge i.val r.val with h|h
    · exact (up i h).1
    have := upper i h;omega
  · intro i j gap l e
    rw [low i (by omega)] at e ⊢
    rw [low j l] at e
    have h := st i.val (j.val-1) (by omega) (by omega)
    rw [← show j.val-1+1=j.val by omega] at e
    by_contra! big
    exact h.not_ge (sk (j.val-1) (by omega) _ e (by omega))
  · intro i gap e
    by_contra! big
    have h := diff i (by omega)
    rw [er] at e
    exact h.not_ge (min' (p i) ⟨⟨e,xw,sep i,big,by omega,.inr (by omega)⟩,px,b,cb,miss⟩)
  · intro i u;exact (up i u).2.trans fw
#print axioms choose

include ori size tr budget in
theorem indexCost (i : Fin c) (ir : r.val ≤ i.val)
    (ok : Fund A m r.val f (p i)) :
    d ≤ (inc A univ (p i) \ insert w (univ.image p)).card := by
  obtain ⟨t,ts,lt,cnt⟩ := ok
  let B := insert w (univ.image p)
  let J := inc A (pool f t) (p i) ∩ B
  let D := univ.filter fun j : Fin c => j.val < i.val ∧ p j∈J
  let K := univ.filter fun j : Fin c => i.val < j.val
  let W := if i.val=r.val then (∅ : Finset V) else {w}
  have what (j) (v : j∈D) : j.val < i.val-1 ∧ t<f (p j) := by
    obtain ⟨ji,jm⟩ := (mem_filter.mp v).2
    obtain ⟨pl,e⟩ := mem_filter.mp (mem_inter.mp jm).1
    have nl : j.val+1≠i.val := fun k => ori _ _ e (tr.path _ _ k)
    exact ⟨by omega,(mem_filter.mp pl).2.resolve_left (tr.positive j).ne'⟩
  have dc : D.card ≤ i.val-1 := by
    have := width D 0 (i.val-1) fun j hj => ⟨by omega,(what j hj).1⟩
    omega
  have kc : K.card ≤ c-(i.val+1) :=
    width K (i.val+1) c fun j h => ⟨(mem_filter.mp h).2,j.isLt⟩
  have sub : J ⊆ W ∪ (D.image p ∪ K.image p) := by
    intro v hv
    obtain ⟨l,b⟩ := mem_inter.mp hv
    have e := (mem_filter.mp l).2
    rcases mem_insert.mp b with ew|k
    · subst v;apply mem_union_left;unfold W;split
      next eq =>
        rw [Fin.ext eq] at e
        exact False.elim (ori _ _ tr.br e)
      exact mem_singleton_self _
    obtain ⟨j,_,rfl⟩ := mem_image.mp k
    apply mem_union_right
    rcases lt_trichotomy j.val i.val with h|h|h
    · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,h,hv⟩))
    · rw [Fin.ext h] at e;exact False.elim (ori _ _ e e)
    exact mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,h⟩))
  have bound : J.card ≤ W.card+D.card+K.card := by
    have u := (card_le_card sub).trans (card_union_le _ _)
    have := card_union_le (D.image p) (K.image p)
    have := card_image_le (f:=p) (s:=D)
    have := card_image_le (f:=p) (s:=K)
    omega
  have wc : W.card=(if i.val=r.val then 0 else 1) := by unfold W;split <;> simp
  have discount : D.card ≤ Terminal.debit A f t (p i) := by
    rw [← card_image_of_injective D tr.inj]
    unfold Terminal.debit
    apply card_le_card
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨ji,jm⟩ := (mem_filter.mp hj).2
    have arc := (mem_filter.mp (mem_inter.mp jm).1).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(what j hj).2⟩,
      arc⟩,(tr.strict j i ji).le⟩
  have part : (inc A (pool f t) (p i) \ B).card+J.card=(inc A (pool f t) (p i)).card :=
    card_sdiff_add_card_inter _ _
  have ext := card_le_card (show inc A (pool f t) (p i) \ B ⊆ inc A univ (p i) \ B from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change d ≤ (inc A univ (p i) \ B).card
  clear * - cnt part ext budget wc bound kc dc ir discount ts size
  split at wc <;> omega
#print axioms indexCost

include ori size tr budget in
theorem lowerCost (i : Fin c) (ir : i.val<r.val) (ok : Fund A m r.val f (p i)) :
    d ≤ (inc A univ (p i) \ insert w (univ.image p)).card+1 := by
  let H := f (p i)
  have hi : 0<H := tr.positive i
  obtain ⟨t,ts,lt,cnt⟩ := ok
  change t<H at lt
  let B := insert w (univ.image p)
  let J := inc A (pool f t) (p i) ∩ B
  let D := univ.filter fun j : Fin c => j.val < i.val ∧ p j∈J
  let K := univ.filter fun j : Fin c => H<j.val ∧ j.val<r.val
  let U := univ.filter fun j : Fin c => r.val<j.val
  let P := if H<r.val then insert (p r) (K.image p) else ∅
  let b : Fin c := ⟨i.val+1,by omega⟩
  have bv : b.val=i.val+1 := rfl

  have what (j) (v : j∈D) : j.val < i.val-1 ∧ t<f (p j) ∧ f (p j)<H := by
    obtain ⟨ji,jm⟩ := (mem_filter.mp v).2
    obtain ⟨pl,e⟩ := mem_filter.mp (mem_inter.mp jm).1
    have nl : j.val+1≠i.val := fun k => ori _ _ e (tr.path _ _ k)
    exact ⟨by omega,(mem_filter.mp pl).2.resolve_left (tr.positive j).ne',tr.strict _ _ ji⟩
  have di : D.card ≤ i.val-1 := by
    have := width D 0 (i.val-1) fun j hj => ⟨by omega,(what j hj).1⟩
    omega
  have uc : U.card ≤ a := by
    have := width U (r.val+1) c fun j h => ⟨(mem_filter.mp h).2,j.isLt⟩
    omega
  have kc : K.card ≤ r.val-H-1 := by
    have sub : K.image Fin.val ⊆ Ioo H r.val := by
      intro v hv
      obtain ⟨j,a,rfl⟩ := mem_image.mp hv
      exact mem_Ioo.mpr (mem_filter.mp a).2
    have := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ioo] at this
    omega
  have sub : J ⊆ insert w (insert (p b) (D.image p ∪ P ∪ U.image p)) := by
    intro v hv
    obtain ⟨a,k⟩ := mem_inter.mp hv
    rcases mem_insert.mp k with e|e
    · exact mem_insert.mpr (.inl e)
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    apply mem_insert_of_mem
    have g := (mem_filter.mp a).2
    by_cases jb : j=b
    · exact mem_insert.mpr (.inl (congrArg p jb))
    apply mem_insert_of_mem
    by_cases upper : r.val<j.val
    · exact mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,upper⟩))
    apply mem_union_left
    by_cases ji : j.val < i.val
    · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,ji,hv⟩))
    have gap : i.val+1<j.val := by
      have h : i≠j := by rintro rfl;exact ori _ _ g g
      omega
    apply mem_union_right
    by_cases jr : j=r
    · subst j
      have hr : H<r.val := tr.wall _ gap g
      unfold P;rw [if_pos hr];exact mem_insert_self _ _
    have hj : H<j.val := tr.skip _ _ gap (by omega) g
    unfold P;rw [if_pos (show H<r.val by omega)]
    exact mem_insert_of_mem (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,hj,by omega⟩))
  have total : J.card ≤ D.card+P.card+U.card+2 := by
    have e := (card_le_card sub).trans (card_insert_le _ _)
    have h := card_insert_le (p b) (D.image p ∪ P ∪ U.image p)
    have hu := card_union_le (D.image p ∪ P) (U.image p)
    have ku := card_image_le (f:=p) (s:=U)
    have j := card_union_le (D.image p) P
    have k := card_image_le (f:=p) (s:=D)
    omega

  have discount : D.card ≤ Terminal.debit A f t (p i) := by
    rw [← card_image_of_injective D tr.inj]
    unfold Terminal.debit
    apply card_le_card
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨ji,jm⟩ := (mem_filter.mp hj).2
    have arc := (mem_filter.mp (mem_inter.mp jm).1).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(what j hj).2.1⟩,
      arc⟩,(tr.strict j i ji).le⟩
  have part : (inc A (pool f t) (p i) \ B).card+J.card=(inc A (pool f t) (p i)).card :=
    card_sdiff_add_card_inter _ _
  have ext := card_le_card (show inc A (pool f t) (p i) \ B ⊆ inc A univ (p i) \ B from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change d ≤ (inc A univ (p i) \ B).card+1
  by_cases low : H<r.val
  · have pc : P.card ≤ K.card+1 := by
      unfold P;rw [if_pos low]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    have lc : D.card ≤ H-t-1 := by
      have inj : Function.Injective (f ∘ p) := by
        intro i j eq
        rcases lt_trichotomy i.val j.val with b|b|b
        · exact False.elim ((tr.strict i j b).ne eq)
        · exact Fin.ext b
        exact False.elim ((tr.strict j i b).ne eq.symm)
      have sub : D.image (f ∘ p) ⊆ Ioo t H := by
        intro v hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        exact mem_Ioo.mpr (what j hj).2
      have z := card_le_card sub
      rw [card_image_of_injective _ inj,Nat.card_Ioo] at z
      omega
    clear * - cnt lc low lt kc total pc uc size hi part ext budget discount
    omega
  have pc : P.card=0 := by simp [P,low]
  clear * - cnt part ext budget total discount pc di uc size ir ts
  omega
#print axioms lowerCost

include ori size tr budget in
theorem tip (ok : Fund A m r.val f w) :
    d ≤ (inc A univ w \ insert w (univ.image p)).card+1 := by
  obtain ⟨t,ts,lt,cnt⟩ := ok
  let B := insert w (univ.image p)
  let J := inc A (pool f t) w ∩ B
  let D := univ.filter fun j => p j∈J
  let E := D.filter fun j => f w < f (p j)
  have what (j) (h : j∈D) : t<f (p j) ∧ A (p j) w := by
    obtain ⟨m,e⟩ := mem_filter.mp (mem_inter.mp (mem_filter.mp h).2).1
    exact ⟨(mem_filter.mp m).2.resolve_left (tr.positive j).ne',e⟩
  have sub : J ⊆ D.image p := by
    intro v hv
    obtain ⟨u,k⟩ := mem_inter.mp hv
    rcases mem_insert.mp k with e|e
    · subst v;have g := (mem_filter.mp u).2;exact False.elim (ori _ _ g g)
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,hv⟩)
  have bound : J.card ≤ D.card := (card_le_card sub).trans card_image_le
  have dc : D.card≤c := by simpa using card_le_univ D
  have large (j) (h : j∈E) : r.val≤j.val :=
    le_of_not_gt fun l => ((mem_filter.mp h).2).not_ge (tr.low _ l)
  have ec : E.card≤c-r.val := width E r.val c (fun j h => ⟨large j h,j.isLt⟩)
  have debit : D.card ≤ E.card + Terminal.debit A f t w := by
    have discount : (D \ E).card ≤ Terminal.debit A f t w := by
      rw [← card_image_of_injective _ tr.inj]
      apply card_le_card
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      obtain ⟨h,l⟩ := mem_sdiff.mp hj
      obtain ⟨rank,arc⟩ := what j h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rank⟩,arc⟩,
        le_of_not_gt fun k => l (mem_filter.mpr ⟨h,k⟩)⟩
    have := card_sdiff_add_card_eq_card (show E⊆D from filter_subset _ _)
    omega
  have part : (inc A (pool f t) w \ B).card+J.card=(inc A (pool f t) w).card :=
    card_sdiff_add_card_inter _ _
  have ext := card_le_card (show inc A (pool f t) w \ B ⊆ inc A univ w \ B from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change d ≤ (inc A univ w \ B).card+1
  omega
#print axioms tip
end BurrP1.Twin.Spine.Fresh
