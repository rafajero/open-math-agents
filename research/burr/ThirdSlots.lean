import ThirdPaint
namespace BurrP1.Twin.Spine.Third
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s c d : ℕ}

include ori in
theorem pick {f : V → ℕ} (ok : Good A f) (y : V) (yr : f y=3) :
    ∃ x z w, A y x ∧ A x z ∧ A y w ∧ f x=2 ∧ f z=1 ∧ 0 < f w ∧ f w ≤ 2 ∧
      w ≠ x ∧ w ≠ z ∧ (f w=2 → ¬ A w x) ∧ (A w z → ¬ A y z) := by
  obtain ⟨⟨x,a,r⟩,_,extra⟩ := ok y (by omega)
  have xr : f x=2 := by omega
  by_cases one : ∃ w, A y w ∧ f w=1
  · obtain ⟨w,b,t⟩ := one
    obtain ⟨i,j,u,v,l,h,n⟩ := (ok x (by omega)).2.1 (by omega)
    obtain ⟨z,xz,zr,nz⟩ : ∃ z, A x z ∧ f z=1 ∧ w ≠ z := by
      by_cases e : w=i
      · exact ⟨j,v,h,e.symm ▸ n⟩
      exact ⟨i,u,l,e⟩
    by_cases bad : A w z ∧ A y z
    · by_cases alt : A x w
      · exact ⟨x,w,z,a,alt,bad.2,xr,t,by omega,by omega,by rintro rfl;omega,nz.symm,
          by omega,fun e => (ori _ _ bad.1 e).elim⟩
      -- Both choices at x may lie outside w. Use one of those choices as the spare.
      by_cases e : A y i ∧ A y j
      · by_cases o : A i j
        · exact ⟨x,i,j,a,u,e.2,xr,l,by omega,by omega,by rintro rfl;omega,n.symm,by omega,
            fun g => (ori _ _ o g).elim⟩
        exact ⟨x,j,i,a,v,e.1,xr,h,by omega,by omega,by rintro rfl;omega,n,by omega,fun g => (o g).elim⟩
      by_cases q : A y i
      · exact ⟨x,j,w,a,v,b,xr,h,by omega,by omega,by rintro rfl;omega,by rintro rfl;contradiction,
          by omega,fun _ h => e ⟨q,h⟩⟩
      exact ⟨x,i,w,a,u,b,xr,l,by omega,by omega,by rintro rfl;omega,by rintro rfl;contradiction,
        by omega,fun _ => q⟩
    exact ⟨x,z,w,a,xz,b,xr,zr,by omega,by omega,by rintro rfl;omega,nz,by omega,fun e h => bad ⟨e,h⟩⟩
  obtain ⟨i,j,u,v,l,h,k,g,n⟩ := extra (by omega)
  have ri : f i=2 := by have : f i ≠ 1 := fun t => one ⟨i,u,t⟩;omega
  have rj : f j=2 := by have : f j ≠ 1 := fun t => one ⟨j,v,t⟩;omega
  obtain ⟨p,w,yp,yw,rp,rw,nw,avoid⟩ :
      ∃ p w, A y p ∧ A y w ∧ f p=2 ∧ f w=2 ∧ w ≠ p ∧ ¬ A w p := by
    by_cases e : A j i
    · exact ⟨j,i,v,u,rj,ri,n,ori _ _ e⟩
    exact ⟨i,j,u,v,ri,rj,n.symm,e⟩
  obtain ⟨z,pz,rz⟩ := (ok p (by omega)).1
  exact ⟨p,z,w,yp,pz,yw,rp,by omega,by omega,by omega,nw,by rintro rfl;omega,fun _ => avoid,
    fun _ e => one ⟨z,e,by omega⟩⟩

include ori in
theorem slots {f : V → ℕ} (safe : Safe A m s f) (p : Fin c → V)
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i))
    (r : ∀ i, f (p i) = i.val+1) (w : V) (fw : 0 < f w) (rw1 : f w ≤ 2)
    (avoid : ∀ i : Fin c, i.val=1 → f w=2 → ¬ A w (p i))
    (y : Fin c) (yr : y.val=2)
    (no : ∀ i : Fin c, i.val=0 → A w (p i) → ¬ A (p y) (p i)) (i : Fin c) :
    m+2 ≤ (inc A univ (p i) \ insert w (univ.image p)).card+c := by
  obtain ⟨t,_,lt,cnt⟩ := safe (p i) (by rw [r];omega)
  rw [r] at lt
  let I := inc A (pool f t) (p i)
  let P := univ.image p
  let S := univ.filter (fun j : Fin c => t ≤ j.val)
  have size : S.card ≤ c-t := by
    have sub : S.image Fin.val ⊆ Ico t c := by
      intro z h
      obtain ⟨v,u,rfl⟩ := mem_image.mp h
      exact mem_Ico.mpr ⟨(mem_filter.mp u).2,v.isLt⟩
    have := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at this
    exact this
  let U := S.filter fun j => A (p j) (p i)
  have sub : I ∩ P ⊆ U.image p := by
    intro v h
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    obtain ⟨w,e⟩ := mem_filter.mp a
    have q := (mem_filter.mp w).2
    rw [r] at q
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,e⟩,rfl⟩
  have a := (card_le_card sub).trans card_image_le
  have si : i ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have b := card_erase_add_one si
  have us : U ⊆ S.erase i := by
    intro j h
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,m⟩
  have h := card_sdiff_add_card_inter I P
  have z : I \ insert w P ⊆ inc A univ (p i) \ insert w (univ.image p) :=
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
  apply le_trans _ (Nat.add_le_add_right (card_le_card z) c)
  change m+1 ≤ I.card+t at cnt
  by_cases hit : w ∈ I
  · obtain ⟨poolw,arc⟩ := mem_filter.mp hit
    have tr := (mem_filter.mp poolw).2
    obtain ⟨j,jm,jn⟩ : ∃ j ∈ S.erase i, ¬ A (p j) (p i) := by
      by_cases e : i.val=0
      · exact ⟨y,mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega),mem_filter.mpr ⟨mem_univ _,by omega⟩⟩,no i e arc⟩
      have neq := avoid i
      have l : t < i.val := by
        by_contra! h
        exact neq (by omega) (by omega) arc
      let j : Fin c := ⟨i.val-1,by omega⟩
      have q : j.val+1=i.val := by unfold j;dsimp;omega
      exact ⟨j,mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega),mem_filter.mpr ⟨mem_univ _,by omega⟩⟩,
        ori _ _ (path _ _ q)⟩
    have sub' : U ⊆ (S.erase i).erase j := fun k hk =>
      mem_erase.mpr ⟨by rintro rfl;exact jn (mem_filter.mp hk).2,us hk⟩
    have := card_le_card sub'
    have := card_erase_add_one jm
    have lose : I \ P ⊆ insert w (I \ insert w P) := by
      intro v hv
      obtain ⟨l,n⟩ := mem_sdiff.mp hv
      by_cases e : v=w
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨l,fun g => n ((mem_insert.mp g).resolve_left e)⟩)
    have := (card_le_card lose).trans (card_insert_le _ _)
    omega
  have sub' : I \ P ⊆ I \ insert w P := by
    intro v hv
    obtain ⟨l,n⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨l,fun g => hit (((mem_insert.mp g).resolve_right n) ▸ l)⟩
  have := card_le_card sub'
  have := card_le_card us
  omega
#print axioms pick
#print axioms slots
end BurrP1.Twin.Spine.Third
