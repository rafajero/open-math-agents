import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Three copies of a pivot in tree packing
Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Related to the residual tree-packing step of @kumagi (#371723) and
its sibling proved by @Furanmai (#372263). Extends the two-way split
in E743.Pivot from Rank.lean. No assertion of the full conjecture.

Theorem criterion characterizes allocations of positive integral weights to
three bins when the total plus two is at most twice the number of weights.
After placing a largest weight in any bin where it fits, every remaining
weight fits somewhere. This is the induction in three.

In a decomposition of K_m, take as weights the positive degrees of the
individual trees at a pivot. Replace this pivot by A,B,C and let each tree
use the copy chosen by its bin. Add D(a,b), a double star, and S(c,d),
a double star with the central edge subdivided. If a+b=c+d=m-1, orient
the sides as in ordinary. Put AB,BC in D and AC in S. The columns 0,1,2
give the owners of the three incidences at each exterior vertex according
to the bin of its old incidence. Replace one column 0 by column 3 for the
subdivision vertex. This uses b,d positive. Columns 4,5 implement a second
variant with two protected parents and a pruned spanning tree.

The geometric interpretation and iteration are external to this file.
The results below concern finite allocations, local rules and counts.
-/

namespace TriplePivot
open Finset
variable {ι : Type*}

def load (s : Finset ι) (w : ι → ℕ) (f : ι → Fin 3) (i : Fin 3) : ℕ :=
  ∑ x ∈ s, if f x = i then w x else 0

def Pays (s : Finset ι) (w : ι → ℕ) (a b c : ℕ) : Prop :=
  ∃ f : ι → Fin 3, load s w f 0 = a ∧ load s w f 1 = b ∧ load s w f 2 = c

theorem restore [DecidableEq ι] (s : Finset ι) (w : ι → ℕ) (f : ι → Fin 3)
    (x : ι) (hx : x ∈ s) (j i : Fin 3) :
    load s w (fun y => if y = x then j else f y) i =
      load (s.erase x) w f i + if j = i then w x else 0 := by
  unfold load
  rw [← sum_erase_add _ _ hx]
  simp only [if_true]
  congr 1
  exact sum_congr rfl fun y hy => by simp [(mem_erase.mp hy).1]

theorem three (s : Finset ι) (w : ι → ℕ) (a b c : ℕ)
    (pos : ∀ x ∈ s, 0 < w x) (total : ∑ x ∈ s, w x = a + b + c)
    (rich : (∑ x ∈ s, w x) + 2 ≤ 2 * s.card ∨ ∀ x ∈ s, w x = 1)
    (fits : ∀ x ∈ s, w x ≤ max a (max b c)) :
    Pays s w a b c := by
  classical
  induction s using Finset.strongInductionOn generalizing a b c with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [sum_empty] at total
      refine ⟨fun _ => 0, ?_⟩
      simp [load]
      omega
    obtain ⟨x,hx,hmax⟩ := exists_max_image s w hs
    have hw := pos x hx
    have cap := fits x hx
    have rem := sum_erase_add s w hx
    have card := card_erase_of_mem hx
    have k := one_le_card.mpr hs
    have pp : ∀ y ∈ s.erase x, 0 < w y := fun y hy => pos y (mem_erase.mp hy).2
    have rr : (∑ y ∈ s.erase x, w y) + 2 ≤ 2 * (s.erase x).card ∨
        ∀ y ∈ s.erase x, w y = 1 := by
      by_cases h : w x = 1
      · right
        intro y hy
        have m := hmax y (mem_erase.mp hy).2
        have := pp y hy
        omega
      left
      rcases rich with r | r
      · omega
      exact (h (r x hx)).elim
    have step : ∀ i j l : ℕ, (∑ y ∈ s.erase x, w y) = i + j + l →
        Pays (s.erase x) w i j l := by
      intro i j l eq
      apply ih _ (erase_ssubset hx) i j l pp eq rr
      intro y hy
      have hw' := pp y hy
      have hm := hmax y (mem_erase.mp hy).2
      have es := sum_erase_add (s.erase x) w hy
      have py : ((s.erase x).erase y).card ≤ ∑ z ∈ (s.erase x).erase y, w z := by
        simpa using (sum_le_sum (s := (s.erase x).erase y) (f := fun _ => 1) (g := w)
          fun z hz => pp z (mem_erase.mp hz).2)
      have cc := card_erase_of_mem hy
      have kc := one_le_card.mpr (show (s.erase x).Nonempty from ⟨y,hy⟩)
      rcases rich with r | r
      · omega
      have := r x hx
      omega
    by_cases ha : w x ≤ a
    · obtain ⟨f,h0,h1,h2⟩ := step (a-w x) b c (by omega)
      refine ⟨fun y => if y = x then 0 else f y, ?_⟩
      simp only [restore s w f x hx, h0,h1,h2]
      simp [Nat.sub_add_cancel ha]
    by_cases hb : w x ≤ b
    · obtain ⟨f,h0,h1,h2⟩ := step a (b-w x) c (by omega)
      refine ⟨fun y => if y = x then 1 else f y, ?_⟩
      simp only [restore s w f x hx, h0,h1,h2]
      simp [Nat.sub_add_cancel hb]
    have hc : w x ≤ c := by omega
    obtain ⟨f,h0,h1,h2⟩ := step a b (c-w x) (by omega)
    refine ⟨fun y => if y = x then 2 else f y, ?_⟩
    simp only [restore s w f x hx, h0,h1,h2]
    simp [Nat.sub_add_cancel hc]
end TriplePivot

namespace TriplePivot
open Finset
variable {ι : Type*}

theorem bound (s : Finset ι) (w : ι → ℕ) (pos : ∀ x ∈ s, 0 < w x)
    {x : ι} (hx : x ∈ s) :
    w x + s.card ≤ (∑ y ∈ s, w y) + 1 := by
  classical
  have h : (s.erase x).card ≤ ∑ y ∈ s.erase x, w y := by
    simpa using (sum_le_sum (s := s.erase x) (f := fun _ => 1) (g := w)
      fun y hy => pos y (mem_erase.mp hy).2)
  have := card_erase_of_mem hx
  have := sum_erase_add s w hx
  omega

theorem criterion (s : Finset ι) (w : ι → ℕ) (a b c : ℕ)
    (pos : ∀ x ∈ s, 0 < w x) (total : ∑ x ∈ s, w x = a + b + c)
    (rich : (∑ x ∈ s, w x) + 2 ≤ 2 * s.card) :
    Pays s w a b c ↔ ∀ x ∈ s, w x ≤ max a (max b c) := by
  classical
  refine ⟨?_, three s w a b c pos total (.inl rich)⟩
  rintro ⟨f,h0,h1,h2⟩ x hx
  have h : w x ≤ load s w f (f x) := by
    unfold load
    rw [← sum_erase_add _ _ hx]
    simp
  have hc : f x = 0 ∨ f x = 1 ∨ f x = 2 := by omega
  rcases hc with e|e|e <;> rw [e] at h <;> omega

theorem ordinary (s : Finset ι) (w : ι → ℕ) (a b c d : ℕ)
    (pos : ∀ x ∈ s, 0 < w x) (total : ∑ x ∈ s, w x = a + b)
    (same : a + b = c + d) (orient : c ≤ a) (large : a ≤ b ∨ d ≤ c)
    (rich : a + b + 2 ≤ 2 * s.card) :
    Pays s w b (a-c) c := by
  apply (criterion s w _ _ _ pos (by omega) (by omega)).mpr
  intro x hx
  have := bound s w pos hx
  omega

theorem protectedPair (s : Finset ι) (w : ι → ℕ) (t v : ℕ)
    (pos : ∀ x ∈ s, 0 < w x) (total : ∑ x ∈ s, w x = 2*t+1)
    (rich : t + v + 4 ≤ s.card) (r : Finset ι) [DecidableEq ι]
    (sub : r ⊆ s) (few : r.card ≤ 3) :
    (∑ i ∈ r, w i) + v ≤ t ∧ Pays (s \ r) w t (1+v) (t - v - ∑ i ∈ r, w i) := by
  have sum := sum_sdiff (f := w) sub
  have count := card_sdiff_of_subset sub
  have cp := card_le_card sub
  have pp : ∀ x ∈ s \ r, 0 < w x := fun x hx => pos x (mem_sdiff.mp hx).1
  have lo : (s \ r).card ≤ ∑ i ∈ s \ r, w i := by
    simpa using (sum_le_sum (s := s \ r) (f := fun _ => 1) (g := w) pp)
  have lr : r.card ≤ ∑ i ∈ r, w i := by
    simpa using (sum_le_sum (s := r) (f := fun _ => 1) (g := w) fun i hi => pos i (sub hi))
  refine ⟨by omega, ?_⟩
  apply (criterion _ _ _ _ _ pp (by omega) (by omega)).mpr
  intro i hi
  have := bound _ _ pp hi
  omega

end TriplePivot

namespace TriplePivot

inductive Role
  | old | dbl | sub | top
  deriving DecidableEq

open Role

def column (i : Fin 6) (j : Fin 3) : Role :=
  if i = 0 then (if j = 0 then old else if j = 1 then dbl else sub)
  else if i = 1 then (if j = 0 then dbl else if j = 1 then old else sub)
  else if i = 2 then (if j = 0 then dbl else if j = 1 then sub else old)
  else if i = 3 then (if j = 0 then old else sub)
  else if i = 4 then (if j = 0 then dbl else if j = 1 then top else old)
  else (if j = 0 then top else if j = 1 then dbl else old)

theorem localRule :
    ∀ i : Fin 6, (∃! j : Fin 3, column i j = old) ∧
      (i ≠ 3 → ∃! j : Fin 3, column i j = dbl) ∧
      (i.val < 3 → ∃! j : Fin 3, column i j = sub) ∧
      (i.val ≥ 4 → ∃! j : Fin 3, column i j = top) := by
  unfold ExistsUnique
  decide

theorem ordinaryCounts (a b c d : ℕ) (hb : 1 ≤ b) (hc : c ≤ a)
    (tot : a + b = c + d) :
    (a-c) + c = a ∧ (b-1) + 1 = b ∧ (b-1) + (a-c) + 1 = d := by omega

theorem protectedCounts (a b c d : ℕ) (hb : 2 ≤ b) (hc : c < a)
    (tot : a + b = c + d + 2) :
    (a-c-1) + c + 1 = a ∧ (b-2) + 2 = b ∧
    (b-2) + (a-c-1) + 1 = d := by omega

theorem reserve (t s l r : ℕ) (hr : r = 10+4*l) (ht : 2*r+3 ≤ t)
    (mass : s + 1 = (t+1)*(2*t+3))
    (blocked : s + r*(t-r-1) ≤ (2*t+2)*(t+3+l) + 2*(t-2-l)) : False := by
  have h : (2*t+2)*(t+3+l) + 2*t =
      (t+1)*(2*t+3) + (5+2*l)*t + 2*l + 3 := by ring
  have h' : (5+2*l)*t < r*(t-r-1) := by
    have hp : 0 < 5+2*l := by omega
    have hq : t < 2*(t-r-1) := by omega
    rw [show r * (t-r-1) = (5+2*l)*(2*(t-r-1)) by rw [hr]; ring]
    exact Nat.mul_lt_mul_of_pos_left hq hp
  omega

theorem renew (t l r i k : ℕ) (hr : r = 10+4*l) (ht : 2*r+3 ≤ t)
    (hi : i < r) (hk : k ≤ l+5+2*i) :
    k < t+l+4 ∧ k+2 ≤ l+5+2*(i+1) := by omega

end TriplePivot
