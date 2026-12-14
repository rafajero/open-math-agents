import ThirdBound
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] {m s c : ℕ}


namespace Wide
def Two (f : V → ℕ) (x : V) := ∃ y z, A x y ∧ A x z ∧ f y=1 ∧ f z=1 ∧ y ≠ z

def Extra (j : ℕ) (f : V → ℕ) (x : V) := ∃ y z, A x y ∧ A x z ∧ 0 < f y ∧ f y ≤ j ∧ 0 < f z ∧ f z ≤ j ∧ y ≠ z

def Need (f : V → ℕ) (x : V) (j : ℕ) :=
  (∃ y, A x y ∧ f y=j) ∧ (j=1 → Two A f x) ∧ (1 ≤ j → Extra A j f x)

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem carry {f g : V → ℕ} {x : V} {j : ℕ} (h : Need A f x j)
    (same : ∀ y, A x y → f y=j → g y=j)
    (lo : 1 ≤ j → ∀ y, A x y → 0 < f y → f y ≤ j → 0 < g y ∧ g y ≤ j) : Need A g x j := by
  obtain ⟨⟨y,e,r⟩,a,b⟩ := h
  refine ⟨⟨y,e,same y e r⟩,?_,?_⟩
  case refine_2 =>
    intro q
    obtain ⟨u,v,w,z,i,k,l,m,n⟩ := b q
    exact ⟨u,v,w,z,(lo q u w i k).1,(lo q u w i k).2,(lo q v z l m).1,(lo q v z l m).2,n⟩
  intro eq
  clear r
  subst j
  obtain ⟨u,v,w,z,i,k,n⟩ := a rfl
  exact ⟨u,v,w,z,same u w i,same v z k,n⟩

def Good (f : V → ℕ) := ∀ x, 1 < f x → Need A f x (f x-1)

def Reserve (m s : ℕ) (f : V → ℕ) : Prop :=
  ∀ x, 0 < f x → ∃ t ≤ s, t < f x ∧ 2*m+1 ≤ 2*(inc A (pool f t) x).card+t

structure Stage (m s : ℕ) (f : V → ℕ) : Prop where
  path : Good A f
  safe : Reserve A m s f
  low : ∀ x y, A x y → 1 < f x → f x ≤ s → f x ≠ f y
  first : 0 < s → ∀ x, f x=1 → ¬ Two A f x
  small : ∀ x, f x = 0 → 0 < s → (inc A univ x).card ≤ m
  fee : ∀ x j, f x = 0 → Need A f x j → 0 < j → j < s →
    2*(inc A (pool f j) x).card + j ≤ 2*m

def Rise (s : ℕ) (f g : V → ℕ) : Prop :=
  ∀ x, f x = g x ∨ (f x < g x ∧ s < g x ∧ (f x=0 ∨ s < f x))

omit [DecidableEq V] [DecidableRel A] in
theorem Rise.keep {f g : V → ℕ} (up : Rise s f g) {t : ℕ} (ts : t ≤ s) :
    pool f t ⊆ pool g t := by
  intro x a
  have := (mem_filter.mp a).2
  exact mem_filter.mpr ⟨mem_univ _,by have := up x;omega⟩

omit [DecidableEq V] in
theorem Stage.grow {f g : V → ℕ} (old : Stage A m s f) (up : Rise s f g)
    (path : Good A g)
    (fresh : ∀ x, f x=0 → 0 < g x → 2*m+1 ≤ 2*(inc A (pool f s) x).card+s) :
    Stage A m s g := by
  refine ⟨path,?_,?_,?_,?_,?_⟩
  · intro x px
    obtain ⟨t,ts,lt,cnt⟩ : ∃ t ≤ s, t < g x ∧ 2*m+1 ≤ 2*(inc A (pool f t) x).card+t := by
      by_cases h : f x = 0
      · exact ⟨s,le_rfl,by have := up x;omega,fresh _ h px⟩
      obtain ⟨t,b,u,a⟩ := old.safe x (by omega)
      exact ⟨t,b,by have := up x;omega,a⟩
    have sub : inc A (pool f t) x ⊆ inc A (pool g t) x := filter_subset_filter _ (up.keep ts)
    exact ⟨t,ts,lt,by have := card_le_card sub;omega⟩
  · intro x y e a b eq
    have := up x
    have := up y
    exact old.low _ _ e (by omega) (by omega) (by omega)
  · intro a x h t
    have e (v) (r : g v=1) : f v=1 := by have := up v;omega
    obtain ⟨u,v,w,z,i,k,n⟩ := t
    exact old.first a x (e x h) ⟨u,v,w,z,e u i,e v k,n⟩
  · intro x z
    exact old.small x (by have := up x;omega)
  intro x y z e a b
  have := up x
  have sub : pool g y ⊆ pool f y := by
    intro v hv
    have := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,by have := up v;omega⟩
  have le := card_le_card (show inc A (pool g y) x ⊆ inc A (pool f y) x from
    filter_subset_filter _ sub)
  have := old.fee _ _ (by omega) (carry A e (fun v _ h => by have := up v;omega) (fun _ v _ _ _ => by have := up v;omega)) a b
  omega

def Peak (m s : ℕ) (f : V → ℕ) : Prop :=
  Stage A m s f ∧ ∀ g, Stage A m s g → (∑ x, g x) ≤ ∑ x, f x

theorem enroll {f : V → ℕ} (peak : Peak A m s f) {x : V} (z : f x=0)
    (arc : 0 < s → Need A f x s) :
    2*(inc A (pool f s) x).card+s ≤ 2*m := by
  by_contra! big
  let g := fun v => if v=x then s+1 else f v
  have up : Rise s f g := by
    intro v
    unfold g
    split
    · subst v;omega
    exact .inl rfl
  have ok : Stage A m s g := by
    apply Stage.grow A peak.1 up
    · intro v a
      by_cases e : v=x
      · subst v
        rw [show g x=s+1 from if_pos rfl] at a ⊢
        simp only [Nat.add_sub_cancel]
        apply carry A (arc (by omega))
        · intro y _ r
          rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega),r]
        intro _ y _ _ _
        rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega)]
        omega
      have q : g v=f v := if_neg e
      rw [q] at a ⊢
      apply carry A (peak.1.path v a)
      · intro y _ r
        rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega),r]
      intro _ y _ _ _
      rw [show g y=f y from if_neg (show y ≠ x by rintro rfl;omega)]
      omega
    intro v h a
    by_cases e : v=x
    · subst v;omega
    rw [show g v=f v from if_neg e] at a
    omega
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,z]⟩
  exact strict.not_ge (peak.2 g ok)
#print axioms Rise.keep
#print axioms carry
#print axioms Stage.grow
#print axioms enroll
end Wide
end BurrP1.Twin.Spine
