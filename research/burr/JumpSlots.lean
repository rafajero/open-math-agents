import JumpTrace
namespace BurrP1.Twin.Spine.Jump
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s l r a d : ℕ}

set_option maxHeartbeats 1200000 in
include ori in
theorem reserve (f : V → ℕ) (safe : Wide.Reserve A m s f) (B : Finset V)
    (size : B.card ≤ l+1) (cap : ∀ t, t < l+r → (B ∩ pool f t).card+t ≤ l+r)
    (hi : ∀ z ∈ B, 0 < f z ∧ f z < l+r)
    (x : V) (xb : x ∈ B) (budget : l+a+d ≤ m+2) :
    2*(a+d) ≤ 2*(inc A univ x \ B).card + r + 2 := by
  obtain ⟨pos,ub⟩ := hi _ xb
  obtain ⟨t,_,lt,cnt⟩ := safe x pos
  let I := inc A (pool f t) x
  let C := B ∩ pool f t
  have cx : x ∈ C := mem_inter.mpr ⟨xb,mem_filter.mpr ⟨mem_univ _,.inr lt⟩⟩
  have cc : C.card+t ≤ l+r := cap t (by omega)
  have sub : I ∩ B ⊆ C.erase x := by
    intro z h
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨q,e⟩ := mem_filter.mp a
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,mem_inter.mpr ⟨b,q⟩⟩
  have u := card_le_card sub
  have v := card_erase_add_one cx
  have g := card_le_card (show C ⊆ B from inter_subset_left)
  have rem := card_sdiff_add_card_inter I B
  have cmp := card_le_card (show I \ B ⊆ inc A univ x \ B from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change 2*m+1 ≤ 2*I.card+t at cnt
  omega
#print axioms reserve

/- Count the path by itself. At a vertex with two steps below it, the immediate
    successor costs a second place. If that successor is below the cutoff,
    a third vertex is below it too. The extra tip is free at the branch. -/
set_option maxHeartbeats 1600000 in
include ori in
theorem inside (f : V → ℕ) (safe : Wide.Reserve A m s f) (p : Fin l → V)
    (pi : Function.Injective (f ∘ p))
    (rank : ∀ j, 0 < f (p j) ∧ f (p j) ≤ l+r-1)
    (x y z w : V) (hx : x ∈ univ.image p) (hy : y ∈ univ.image p) (hz : z ∈ univ.image p)
    (edge : A x y) (down : f z < f y) (up : f y < f x) (budget : l+a+d ≤ m+2) :
    let F := (inc A univ x \ insert w (univ.image p)).card
    2*(a+d) ≤ 2*F + r ∧ (A x w → 2*(a+d)+2 ≤ 2*F+r) := by
  let P := univ.image p
  have lim (v) (h : v ∈ P) : 0 < f v ∧ f v ≤ l+r-1 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact rank j
  obtain ⟨pos,ub⟩ := lim _ hx
  obtain ⟨t,_,lt,cnt⟩ := safe x pos
  let I := inc A (pool f t) x
  let C := P ∩ pool f t
  have cx : x ∈ C := mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,.inr lt⟩⟩
  have cc : C.card+t ≤ l+r-1 := by
    have R : C.image f ⊆ Ioo t (l+r) := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      have := lim u (mem_inter.mp hu).1
      have := (mem_filter.mp (mem_inter.mp hu).2).2
      exact mem_Ioo.mpr ⟨by omega,by omega⟩
    have fi : Set.InjOn f C := by
      intro v hv u hu eq
      obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_inter.mp hv).1
      obtain ⟨k,_,rfl⟩ := mem_image.mp (mem_inter.mp hu).1
      exact congrArg p (pi eq)
    have := card_le_card R
    rw [card_image_of_injOn fi,Nat.card_Ioo] at this;omega
  have sub : I ∩ P ⊆ C.erase x := by
    intro v h
    obtain ⟨b,g⟩ := mem_inter.mp h
    obtain ⟨k,e⟩ := mem_filter.mp b
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,mem_inter.mpr ⟨g,k⟩⟩
  have no : y ∉ I := fun h => ori _ _ edge (mem_filter.mp h).2
  have u := card_le_card sub
  have v := card_erase_add_one cx
  have sz : P.card ≤ l := card_image_le.trans (by simp)
  have py : y ∈ P.erase x := mem_erase.mpr ⟨by rintro rfl;omega,hy⟩
  have b1 := card_erase_add_one (show x ∈ P from hx)
  have b2 := card_erase_add_one py
  have slim : I ∩ P ⊆ (P.erase x).erase y := by
    intro v h
    exact mem_erase.mpr ⟨by rintro rfl;exact no (mem_inter.mp h).1,mem_erase.mpr
      ⟨(mem_erase.mp (sub h)).1,(mem_inter.mp h).2⟩⟩
  have bill : 2*(I ∩ P).card+t+5 ≤ 2*l+r := by
    by_cases good : t < f y
    · have cy : y ∈ C.erase x := mem_erase.mpr ⟨(mem_erase.mp py).1,
        mem_inter.mpr ⟨hy,mem_filter.mpr ⟨mem_univ _,.inr good⟩⟩⟩
      have s' : I ∩ P ⊆ (C.erase x).erase y := fun v h => mem_erase.mpr
        ⟨(mem_erase.mp (slim h)).1,sub h⟩
      have := card_le_card slim
      have := card_le_card s'
      have := card_erase_add_one cy
      omega
    have pz : z ∈ (P.erase x).erase y := mem_erase.mpr ⟨by rintro rfl;omega,
      mem_erase.mpr ⟨by rintro rfl;omega,hz⟩⟩
    have s' : I ∩ P ⊆ ((P.erase x).erase y).erase z := by
      intro v h
      refine mem_erase.mpr ⟨?_,slim h⟩
      rintro rfl
      have := lim _ hz
      have := (mem_filter.mp (mem_filter.mp (mem_inter.mp h).1).1).2
      omega
    have := card_le_card s'
    have := card_erase_add_one pz
    omega
  let U := inc A univ x \ insert w P
  have rem := card_sdiff_add_card_inter I P
  change 2*m+1 ≤ 2*I.card+t at cnt
  have free : I \ P ⊆ insert w U := by
    intro v h
    obtain ⟨g,k⟩ := mem_sdiff.mp h
    by_cases e : v=w
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp g).2⟩,
      fun b => (mem_insert.mp b).elim e k⟩)
  have := (card_le_card free).trans (card_insert_le _ _)
  change 2*(a+d) ≤ 2*U.card+r ∧ (A x w → 2*(a+d)+2 ≤ 2*U.card+r)
  refine ⟨by omega,fun e => ?_⟩
  have ss : I \ P ⊆ U := by
    intro v h
    exact (mem_insert.mp (free h)).resolve_left (by
      rintro rfl;exact ori _ _ e (mem_filter.mp (mem_sdiff.mp h).1).2)
  have := card_le_card ss
  omega
#print axioms inside
end BurrP1.Twin.Spine.Jump
