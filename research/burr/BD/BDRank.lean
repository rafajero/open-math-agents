import BDEnroll
/- BD, avanço de estágios positivos. Adaptação de AVRank. -/
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop)
  [DecidableRel A] {m s c : ℕ}

namespace PairStage
open Wide Ascent
set_option maxHeartbeats 3000000
theorem untie (irr : ∀ v, ¬ A v v) {f : V → ℕ} (peak : Peak A m s f) {x y : V}
    (xy : A x y) (rank : f x=s+1) (eq : f x=f y) (posS : 0 < s) : False := by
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

  let g := fun v => if R v then f v+1 else f v
  have above (v) (u : R v) : s < f v := by
    rcases grows v u with e|e
    · subst v;omega
    omega
  have up : Wide.Rise s f g := by
    intro v
    unfold g
    split
    next h => have := above v h;omega
    exact .inl rfl
  have ok : Stage A m s g := by
    apply Stage.grow A peak.1 up
    · intro v hv
      by_cases e : v=x
      · subst v
        rw [show g x=f x+1 from if_pos rx,Nat.add_sub_cancel]
        have keep (w) (xw : A x w) (r : f w ≤ f x) : g w=f w := by
          have ne' : w ≠ x := by rintro rfl;exact irr _ xw
          exact if_neg fun u => (not_lt.mpr r) ((grows w u).resolve_left ne')
        refine ⟨⟨y,xy,(keep y xy eq.ge).trans eq.symm⟩,?_⟩
        intro _
        obtain ⟨w,a,b⟩ := (peak.1.path x (by omega)).1
        have u := keep w a (by omega)
        have t := keep y xy eq.ge
        exact ⟨y,w,xy,a,by omega,by omega,by omega,by omega,by rintro rfl;omega⟩
      by_cases u : R v
      · obtain ⟨w,k,st⟩ := (Relation.ReflTransGen.cases_tail u).resolve_left e
        have := st.2.2
        rw [show g v=f v+1 from if_pos u,Nat.add_sub_cancel]
        refine ⟨⟨w,st.1,by rw [show g w=f w+1 from if_pos k,this]⟩,
          ?_⟩
        intro _
        have := above w k
        obtain ⟨i,j,a,b,c,d,l,r,n⟩ := (peak.1.path v (by omega)).2 (by omega)
        have lo (z) (e : 0 < f z) (u : f z ≤ f v-1) : 0 < g z ∧ g z ≤ f v := by unfold g;split <;> omega
        exact ⟨i,j,a,b,(lo i c d).1,(lo i c d).2,(lo j l r).1,(lo j l r).2,n⟩
      have val : g v = f v := if_neg u
      rw [val] at hv ⊢
      apply PairStage.carry A (peak.1.path v hv)
      · intro w p q
        have nw : ¬R w := fun k => u (Relation.ReflTransGen.tail k (show step w v from ⟨p,by omega,by omega⟩))
        exact (show g w=f w from if_neg nw).trans q
      intro h w p q l
      by_cases k : R w
      · have : f w ≠ f v-1 := fun eq => u (Relation.ReflTransGen.tail k (show step w v from ⟨p,q,by omega⟩))
        rw [show g w=f w+1 from if_pos k];omega
      rw [show g w=f w from if_neg k];omega
    · intro v u e pu lt
      by_cases h : R u
      · have hv : f u+1=f v → R v :=
          fun k => Relation.ReflTransGen.tail h (show step u v from ⟨e,pu,k⟩)
        unfold g;rw [if_pos h];split
        · omega
        next no => have : f u+1≠f v := fun z => no (hv z)
                   omega
      unfold g;rw [if_neg h];split <;> omega
    · intro _ v u _ z a _
      have nv : ¬ R v := fun k => by have := above v k;omega
      rw [show g v=f v from if_neg nv] at a
      omega
    intro v z a
    have nv : ¬ R v := fun k => by have := above v k;omega
    rw [show g v=f v from if_neg nv] at a
    omega
  have strict : (∑ v, f v) < ∑ v, g v :=
    sum_lt_sum (fun v _ => by have := up v;omega) ⟨x,mem_univ _,by simp [g,rx]⟩
  exact strict.not_ge (peak.2 g ok)

theorem advance (ori : ∀ x y, A x y → ¬ A y x) {f : V → ℕ}
    (posS : 0 < s) (peak : Peak A m s f) : Stage A m (s+1) f := by
  have old := peak.1
  refine ⟨old.path,?_,?_,?_,?_,?_⟩
  · intro x h
    obtain ⟨t,a,b,c⟩ := old.safe _ h
    exact ⟨t,by omega,b,c⟩
  · intro x y xy h l e
    by_cases a : f x ≤ s
    · exact old.low _ _ xy h a e
    exact untie A (fun v h => ori _ _ h h) peak xy (by omega) e posS
  · exact fun _ => old.first posS
  · exact fun x z _ => old.small x z posS
  intro x y z xy pos l
  by_cases a : y < s
  · exact old.fee _ _ z xy pos a
  have b := enroll A ori peak z (fun _ => by rw [show s=y by omega];exact xy)
  rw [show y=s by omega];exact b

theorem stages (ori : ∀ x y, A x y → ¬ A y x)
    (bd : ∀ s f, Stage A m s f → ∀ v, f v < c) (n : ℕ) :
    ∃ f, Stage A m n f := by
  have start : Unified.Stage A m 0 (fun _ => 0 : V → ℕ) :=
    ⟨fun _ a => by omega,fun _ a => by omega,
      fun _ _ _ a => by omega,fun a => by omega,fun _ _ a => by omega,fun _ _ _ _ a => by omega⟩
  induction n with
  | zero => exact ⟨_,initial A start⟩
  | succ n ih =>
    by_cases zero : n=0
    · subst n
      let R := (univ : Finset (V → Fin c)).filter fun g => Unified.Stage A m 0 (fun v => (g v).val)
      have nonempty : R.Nonempty :=
        ⟨fun v => ⟨0,bd 0 _ (initial A start) v⟩,mem_filter.mpr ⟨mem_univ _,start⟩⟩
      obtain ⟨g,hg,top⟩ := R.exists_max_image (fun k => ∑ x, (k x).val) nonempty
      apply seed A ori (f:=fun v => (g v).val)
      refine ⟨(mem_filter.mp hg).2,?_⟩
      intro f ok
      exact top (fun v => ⟨f v,bd 0 f (initial A ok) v⟩) (mem_filter.mpr ⟨mem_univ _,ok⟩)
    obtain ⟨h,a⟩ := ih
    let R := (univ : Finset (V → Fin c)).filter fun g => Stage A m n (fun v => (g v).val)
    have nonempty : R.Nonempty :=
      ⟨fun v => ⟨h v,bd n h a v⟩,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    obtain ⟨g,hg,top⟩ := R.exists_max_image (fun k => ∑ x, (k x).val) nonempty
    refine ⟨fun v => (g v).val,advance A ori (s:=n) (by omega) ⟨(mem_filter.mp hg).2,?_⟩⟩
    intro f ok
    exact top (fun v => ⟨f v,bd n f ok v⟩) (mem_filter.mpr ⟨mem_univ _,ok⟩)
#print axioms untie
#print axioms advance
#print axioms stages
end PairStage
end BurrP1.Twin.Spine
