import SpineIn
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] {m s c : ℕ}

def pool (f : V → ℕ) (t : ℕ) := univ.filter fun x => f x = 0 ∨ t < f x

def Safe (m s : ℕ) (f : V → ℕ) : Prop :=
  ∀ x, 0 < f x → ∃ t ≤ s, t < f x ∧ m+1 ≤ (inc A (pool f t) x).card + t

/-- At the start of stage s the positive ranks through s are fixed.
    Outgoing arcs to ranks strictly below s have been charged. -/
structure Stage (m s : ℕ) (f : V → ℕ) : Prop where
  path : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f
  safe : Safe A m s f
  low : ∀ x y, A x y → 0 < f x → f x ≤ s → f x ≠ f y
  small : ∀ x, f x = 0 → 0 < s → (inc A univ x).card ≤ m
  fee : ∀ x y, f x = 0 → A x y → 0 < f y → f y < s →
    (inc A (univ \ Mark f) x).card + f y ≤ m

def Rise (s : ℕ) (f g : V → ℕ) : Prop :=
  ∀ x, f x = g x ∨ (f x < g x ∧ s < g x)

omit [DecidableEq V] [DecidableRel A] in
theorem Rise.keep {f g : V → ℕ} (up : Rise s f g) {t : ℕ} (ts : t ≤ s) :
    pool f t ⊆ pool g t := by
  intro x a
  have := (mem_filter.mp a).2
  exact mem_filter.mpr ⟨mem_univ _,by have := up x;omega⟩

theorem Stage.grow {f g : V → ℕ} (old : Stage A m s f) (up : Rise s f g)
    (path : Valid (Thirteen.flip A) univ (fun _ => 0) 0 g)
    (fresh : ∀ x, f x=0 → 0 < g x → m+1 ≤ (inc A (pool f s) x).card+s) :
    Stage A m s g := by
  refine ⟨path,?_,?_,?_,?_⟩
  · intro x px
    obtain ⟨t,ts,lt,cnt⟩ : ∃ t ≤ s, t < g x ∧ m+1 ≤ (inc A (pool f t) x).card+t := by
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
  · intro x z
    exact old.small x (by have := up x;omega)
  intro x y z e a b
  have := up x
  have := up y
  have sub : univ \ Mark g ⊆ univ \ Mark f := by
    apply sdiff_subset_sdiff Subset.rfl
    intro v h
    have := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, by have := up v;omega⟩
  have le := card_le_card (show inc A (univ \ Mark g) x ⊆ inc A (univ \ Mark f) x from
    filter_subset_filter _ sub)
  have := old.fee _ _ (by omega) e (by omega) (by omega)
  omega

def Peak (m s : ℕ) (f : V → ℕ) : Prop :=
  Stage A m s f ∧ ∀ g, Stage A m s g → (∑ x, g x) ≤ ∑ x, f x

theorem enroll {f : V → ℕ} (peak : Peak A m s f) {x : V} (z : f x=0)
    (arc : 0 < s → ∃ y, A x y ∧ f y=s) :
    (inc A (pool f s) x).card+s ≤ m := by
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
      refine ⟨mem_univ _,by omega,fun b => ?_⟩
      by_cases e : v=x
      · subst v
        simp only [g,if_pos rfl] at b ⊢
        obtain ⟨y,xy,r⟩ := arc (by omega)
        exact ⟨y,xy,by rw [if_neg (show y ≠ x by rintro rfl;omega),r]⟩
      have q : g v=f v := if_neg e
      obtain ⟨y,xy,r⟩ := (peak.1.path v (by omega)).2.2 (by omega)
      have ne : y ≠ x := by rintro rfl;omega
      exact ⟨y,xy,by rw [q,show g y=f y from if_neg ne,r]⟩
    intro v h a
    by_cases e : v=x
    · subst v;omega
    rw [show g v=f v from if_neg e] at a
    omega
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,z]⟩
  exact strict.not_ge (peak.2 g ok)
#print axioms Rise.keep
#print axioms Stage.grow
#print axioms enroll
end BurrP1.Twin.Spine
