import AVDown
import AUFull
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop)
  [DecidableRel A] {m s c : ℕ}


namespace Unified
open Wide Ascent


set_option maxHeartbeats 3000000

/-- Charge each rank only once across both directions below the cut. -/
noncomputable def both (f : V → ℕ) (q : ℕ) (x : V) :=
  out A (Rich.Low f q) x ∪ inc A (Rich.Low f q) x

def Bill (m : ℕ) (f : V → ℕ) (x : V) (q δ : ℕ) :=
  Rich.FullCert A m f x q ∧
    (0<q → 2*m+1+δ ≤ 2*(inc A (pool f q) x).card+((both A f q x).image f).card)

theorem transfer {f g : V → ℕ} (up : Wide.Rise s f g) {t : ℕ} (ts : t≤s)
    (x : V) (b a : ℕ) (le : 0<t → b≤a) (old : Bill A m f x t a) :
    Bill A m g x t b := by
  obtain ⟨l,p⟩ := Rich.freeze up ts
  have eq : (both A g t x).image f=(both A g t x).image g := by
    apply image_congr
    intro v hv
    have mem : v∈Rich.Low g t := by
      rcases mem_union.mp hv with h|h <;> exact (mem_filter.mp h).1
    have := (mem_filter.mp mem).2
    have := up v
    omega
  refine ⟨(Rich.maintain A up ts x).mp old.1,fun pos => ?_⟩
  have h := old.2 pos
  have e : both A f t x=both A g t x := by unfold both;rw [l]
  rw [p,e,eq] at h
  have := le pos
  omega

theorem back {f g : V → ℕ} (up : Wide.Rise s f g) {t : ℕ} (ts : t≤s)
    (x : V) (ok : Bill A m g x t (inc A (High g t) x).card) :
    Bill A m f x t (inc A (High f t) x).card := by
  obtain ⟨l,p⟩ := Rich.freeze up ts
  have eq : (both A g t x).image f=(both A g t x).image g := by
    apply image_congr
    intro v hv
    have mem : v∈Rich.Low g t := by
      rcases mem_union.mp hv with h|h <;> exact (mem_filter.mp h).1
    have := (mem_filter.mp mem).2
    have := up v
    omega
  have sub : inc A (High f t) x ⊆ inc A (High g t) x := by
    apply filter_subset_filter
    intro v hv
    have := (mem_filter.mp hv).2
    have := up v
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  refine ⟨(Rich.maintain A up ts x).mpr ok.1,fun pos => ?_⟩
  have h := ok.2 pos
  have e : both A f t x=both A g t x := by unfold both;rw [l]
  rw [p,e,eq]
  have := card_le_card sub
  omega
#print axioms transfer
#print axioms back

def Reserve (m s : ℕ) (f : V → ℕ) : Prop :=
  ∀ x, 0 < f x → ∃ t ≤ s, t < f x ∧ Bill A m f x t (Terminal.debit A f t x)

structure Stage (m s : ℕ) (f : V → ℕ) : Prop where
  path : Wide.Good A f
  safe : Reserve A m s f
  low : ∀ x y, A x y → 1 < f x → f x ≤ s → f x ≠ f y
  first : 0 < s → ∀ x, f x=1 → ¬ Wide.Two A f x
  small : ∀ x, f x = 0 → 0 < s → (inc A univ x).card ≤ m
  fee : ∀ x j, f x = 0 → Wide.Need A f x j → 0 < j → j < s →
    ¬ Bill A m f x j (inc A (High f j) x).card

theorem Stage.grow {f g : V → ℕ} (old : Stage A m s f) (up : Wide.Rise s f g)
    (path : Wide.Good A g)

    (keep : ∀ v u, A v u → 0<f u → f u<f v → g u<g v)
    (newout : 0<s → ∀ v u, A v u → f v=0 → 0<g v → 0<f u → g u<g v)
    (fresh : ∀ x, f x=0 → 0 < g x → Bill A m f x s (Terminal.debit A g s x)) :
    Stage A m s g := by
  refine ⟨path,?_,?_,?_,?_,?_⟩
  · intro x px
    by_cases h : f x=0
    · exact ⟨s,le_rfl,by have := up x;omega,transfer A up le_rfl x _ _ (fun _ => le_rfl) (fresh x h px)⟩
    obtain ⟨t,ts,lt,cnt⟩ := old.safe x (by omega)
    refine ⟨t,ts,by have := up x;omega,transfer A up ts x _ _ ?_ cnt⟩
    intro pos
    apply card_le_card
    intro v hv
    obtain ⟨e,l⟩ := mem_filter.mp hv
    obtain ⟨hi,arc⟩ := mem_filter.mp e
    have gh := (mem_filter.mp hi).2
    have rise := up v
    have fh : 0<f v := by
      by_contra! z
      exact l.not_gt (newout (by omega) v x arc (by omega) (by omega) (by omega))
    have le : f v≤f x := le_of_not_gt fun hlt => l.not_gt (keep v x arc (by omega) hlt)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,arc⟩,le⟩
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
  have bill := old.fee x y (by omega) (Wide.carry A e (fun v _ h => by have := up v;omega)
    (fun _ v _ _ _ => by have := up v;omega)) a b
  exact fun h => bill (back A up b.le x h)

def Peak (m s : ℕ) (f : V → ℕ) : Prop :=
  Stage A m s f ∧ ∀ g, Stage A m s g → (∑ x, g x) ≤ ∑ x, f x

#print axioms Stage.grow
end Unified
end BurrP1.Twin.Spine
