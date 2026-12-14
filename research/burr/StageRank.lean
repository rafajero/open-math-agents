import StagePool
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] {m s c : ℕ}

theorem untie {f : V → ℕ} (peak : Peak A m s f) {x y : V}
    (xy : A x y) (ne : x ≠ y) (rank : f x=s+1) (eq : f x=f y) : False := by
  let step := fun a b => A b a ∧ 0 < f a ∧ f a + 1 = f b
  let R := Relation.ReflTransGen step x
  have rx : R x := .refl
  have grows (v) (a : R v) : v=x ∨ f x < f v := by
    induction a with
    | refl => exact .inl rfl
    | @tail u v _ st ih =>
      right
      have := st.2.2
      rcases ih with e|e
      · subst u;omega
      omega
  have ny : ¬R y := fun u => ((grows y u).resolve_left ne.symm).ne eq
  let g := fun v => if R v then f v+1 else f v
  have above (v) (u : R v) : s < f v := by
    rcases grows v u with e|e
    · subst v;omega
    omega
  have up : Rise s f g := by
    intro v
    unfold g
    split
    next h => have := above v h;omega
    exact .inl rfl
  have ok : Stage A m s g := by
    apply Stage.grow A peak.1 up
    · intro v hv
      refine ⟨mem_univ _,by omega,fun b => ?_⟩
      by_cases e : v=x
      · subst v;exact ⟨y,xy,by simp [g,rx,ny,eq]⟩
      by_cases u : R v
      · obtain ⟨w,k,st⟩ := (Relation.ReflTransGen.cases_tail u).resolve_left e
        have := st.2.2
        exact ⟨w,st.1,by simp only [g,if_pos u,if_pos (show R w from k)];omega⟩
      have val : g v = f v := if_neg u
      obtain ⟨w,p,q⟩ := (peak.1.path v (by omega)).2.2 (by omega)
      have nw : ¬R w := fun k => u (Relation.ReflTransGen.tail k (show step w v from ⟨p,by omega,q⟩))
      exact ⟨w,p,by rw [val,show g w=f w from if_neg nw,q]⟩
    intro v z a
    have nv : ¬ R v := fun k => by have := above v k;omega
    rw [show g v=f v from if_neg nv] at a
    omega
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,rx]⟩
  exact strict.not_ge (peak.2 g ok)

theorem advance (ori : ∀ x y, A x y → ¬ A y x) {f : V → ℕ}
    (peak : Peak A m s f) : Stage A m (s+1) f := by
  have old := peak.1
  refine ⟨old.path,?_,?_,?_,?_⟩
  · intro x h
    obtain ⟨t,a,b,c⟩ := old.safe _ h
    exact ⟨t,by omega,b,c⟩
  · intro x y xy h l e
    by_cases a : f x ≤ s
    · exact old.low _ _ xy h a e
    exact untie A peak xy (by rintro rfl;exact ori _ _ xy xy) (by omega) e
  · intro x z _
    by_cases a : 0 < s
    · exact old.small x z a
    have all : pool f s = univ := by
      ext v
      simp only [pool,mem_filter,mem_univ,true_and,iff_true]
      omega
    have := enroll A peak z (fun p => (a p).elim)
    rw [all] at this
    omega
  intro x y z xy pos l
  by_cases a : f y < s
  · exact old.fee _ _ z xy pos a
  have b := enroll A peak z (fun _ => ⟨y,xy,by omega⟩)
  have sub : univ \ Mark f ⊆ pool f s := by
    intro v h
    have t : ¬0 < f v := fun p => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,p⟩)
    exact mem_filter.mpr ⟨mem_univ _,.inl (by omega)⟩
  have := card_le_card (show inc A (univ \ Mark f) x ⊆ inc A (pool f s) x from
    filter_subset_filter _ sub)
  omega

theorem stages (ori : ∀ x y, A x y → ¬ A y x)
    (bd : ∀ s f, Stage A m s f → ∀ v, f v < c) (n : ℕ) :
    ∃ f, Stage A m n f := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0,fun _ a => by omega,fun _ a => by omega,
      fun _ _ _ a => by omega,fun _ _ a => by omega,fun _ _ _ _ a => by omega⟩
  | succ n ih =>
    obtain ⟨h,a⟩ := ih
    let R := (univ : Finset (V → Fin c)).filter fun g => Stage A m n (fun v => (g v).val)
    have nonempty : R.Nonempty :=
      ⟨fun v => ⟨h v,bd n h a v⟩,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    obtain ⟨g,hg,top⟩ := R.exists_max_image (fun k => ∑ x, (k x).val) nonempty
    refine ⟨fun v => (g v).val,advance A ori (s:=n) ⟨(mem_filter.mp hg).2,?_⟩⟩
    intro f ok
    exact top (fun v => ⟨f v,bd n f ok v⟩) (mem_filter.mpr ⟨mem_univ _,ok⟩)
#print axioms untie
#print axioms advance
#print axioms stages
end BurrP1.Twin.Spine
