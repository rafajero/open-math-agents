import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp

/-!
# Quota blocks, pair prices and simultaneous visibility

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, December 2026.
For the bounded-degree tree packing problem, R2.H3.R2.H1 (reduction by
@science-prince). This file proves local lemmas, not the packing statement.

* Board.shortLayout rounds colour counts and pairs within each block.
* M7.accept conditions a finite product on simultaneous tests by a discrete
  exponential bound, preserving event prices and rare conditional estimates.
* M7.colour and M7.birth use this same accepted draw. Stage assumes global
  regularity and an explicit tail inequality. Birth also uses local degrees.
* M7.overlap and M7.pairs bound the error for arbitrary pairs of eligible
  labels. The within-block correction is at most 1/(4(v-1)), even for
  overlapping slot sets. There is no such term between distinct blocks.
-/
namespace QuotaBlocks743
open Finset
noncomputable section
namespace FP53

theorem bern (h : ℝ) (pos : 0 < h) (z : ℤ) : 1 + (z:ℝ)*h ≤ (1+h)^z := by
  cases z with
  | ofNat n =>
    simpa using one_add_mul_le_pow (show -2 ≤ h by linarith) n
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow,Int.cast_negSucc]
    have t : 0 < 1+h := by linarith
    have a : -h ≤ (1+h)⁻¹ - 1 := by
      rw [le_sub_iff_add_le]
      apply le_of_mul_le_mul_right _ t
      rw [inv_mul_cancel₀ t.ne']
      nlinarith [sq_nonneg h]
    have b := one_add_mul_le_pow (show -2 ≤ (1+h)⁻¹ - 1 by
      linarith [inv_pos.mpr t]) (n+1)
    rw [show 1+((1+h)⁻¹-1) = (1+h)⁻¹ by ring] at b
    have c := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) (n+1))
    apply le_trans _ b
    nlinarith only [c]

theorem factor (h x : ℝ) (z : ℤ) (pos : 0 < h) (safe : -1 ≤ 2*x)
    (bound : (z:ℝ)*h ≤ x-2*x^2) : (1+h)^z ≤ 1+x := by
  have t := bern h pos (-z)
  rw [Int.cast_neg,zpow_neg] at t
  have u : 0 < (1+h)^z := zpow_pos (by linarith) _
  apply le_of_mul_le_mul_right _ (inv_pos.mpr u)
  rw [mul_inv_cancel₀ u.ne']
  have a : 1-x+2*x^2 ≤ ((1+h)^z)⁻¹ := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 1+x))
  nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]

def value (h r : ℝ) := (1+h)^⌊r/h⌋

theorem tick {h r t x : ℝ} (pos : 0 < h) (safe : -1 ≤ 2*x)
    (step : t-r ≤ x-2*x^2-h) : value h t ≤ value h r * (1+x) := by
  have b : (↑(⌊t/h⌋-⌊r/h⌋) : ℝ)*h ≤ x-2*x^2 := by
    rw [Int.cast_sub]
    have u := (le_div_iff₀ pos).mp (Int.floor_le (t/h))
    have v := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one (r/h))
    linarith
  have a := factor _ _ _ pos safe b
  have nh : 0 < 1+h := by linarith
  have q := mul_le_mul_of_nonneg_left a (zpow_pos nh ⌊r/h⌋).le
  rw [← zpow_add₀ nh.ne',add_sub_cancel] at q
  exact q

end FP53
end
section
open Finset
open scoped Classical
noncomputable section
namespace CentC
variable {V Ω : Type} [DecidableEq V] [Fintype Ω]

def hit (p : Prop) : ℝ := if p then 1 else 0

theorem hits {X : Type} (W : Finset X) (p : X → Prop) :
    ∑ x ∈ W, hit (p x) = (W.filter p).card := by
  simp [hit,sum_boole]

end CentC
end
/- CENT08. Rafael Jerônimo de Lima e Silva and Codex. -/
open Finset CentC
open scoped Classical
noncomputable section
namespace CentD
lemma sumDiv {X : Type} (s : Finset X) (f : X → ℝ) (r : ℝ) :
    (∑ x ∈ s, f x) / r = ∑ x ∈ s, f x / r := by simp [div_eq_mul_inv,sum_mul]
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
def mass (p : Ω → ℝ) (A : Ω → Prop) := ∑ w, p w * hit (A w)
def retain (p : Ω → ℝ) (A : Ω → Prop) (w : Ω) := p w * hit (A w) / mass p A

theorem reject (p : Ω → ℝ) (nn : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (A : Ω → Prop) (pos : 0 < mass p A) :
    (∀ w, 0 ≤ retain p A w) ∧ (∑ w, retain p A w = 1) ∧
    (∀ w, 0 < retain p A w → 0 < p w ∧ A w) ∧
    ∀ f : Ω → ℝ, (∀ w, 0 ≤ f w) → (∀ w, f w ≤ 1) →
      |(∑ w, retain p A w * f w) - ∑ w, p w * f w| ≤ 1 - mass p A := by
  have le (w) : p w * hit (A w) ≤ p w := by
    by_cases h : A w <;> simp [hit,h,nn]
  have low (w) : 0 ≤ retain p A w :=
    div_nonneg (mul_nonneg (nn w) (by unfold hit;split <;> norm_num)) pos.le
  have sum : ∑ w, retain p A w = 1 := by
    unfold retain
    rw [← CentD.sumDiv]
    exact div_self pos.ne'
  refine ⟨low,sum,?_,?_⟩
  · intro w h
    by_cases g : A w
    · refine ⟨(nn w).lt_of_ne fun e => ?_,g⟩
      simp [retain,← e] at h
    simp [retain,hit,g] at h
  intro f lo hi
  have scale : (∑ w, retain p A w * f w) * mass p A = ∑ w, p w * hit (A w) * f w := by
    rw [sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_right_comm,retain,div_mul_cancel₀ _ pos.ne']
  have err : 0 ≤ (∑ w, p w * f w) - (∑ w, retain p A w * f w) * mass p A ∧
      (∑ w, p w * f w) - (∑ w, retain p A w * f w) * mass p A ≤ 1 - mass p A := by
    rw [scale,← sum_sub_distrib]
    simp_rw [← sub_mul]
    constructor
    · exact sum_nonneg fun w _ => mul_nonneg (sub_nonneg.mpr (le w)) (lo w)
    rw [← total, mass, ← sum_sub_distrib]
    exact sum_le_sum fun w _ => mul_le_of_le_one_right (sub_nonneg.mpr (le w)) (hi w)
  have a := sub_nonneg.mpr (show mass p A ≤ 1 from
    (sum_le_sum (fun w _ => le w)).trans_eq total)
  have b : 0 ≤ ∑ w, retain p A w * f w := sum_nonneg fun w _ => mul_nonneg (low w) (lo w)
  have c : (∑ w, retain p A w * f w) ≤ 1 := (sum_le_sum fun w _ =>
    mul_le_of_le_one_right (low w) (hi w)).trans_eq sum
  rw [abs_le]
  constructor <;> linarith only [err.1, err.2, mul_nonneg b a,
    mul_nonneg (sub_nonneg.mpr c) a]

end CentD
end
end
section
open Finset
noncomputable section
namespace CentE
variable {V : Type} [DecidableEq V]
def Regular (G : V → Finset V) (U : Finset V) (p e : ℝ) : Prop :=
  (∀ x, |((U ∩ G x).card : ℝ) - p*U.card| ≤ e) ∧
  ∀ x y, x ≠ y → |((U ∩ (G x ∩ G y)).card : ℝ) - p^2*U.card| ≤ e
namespace Setup
lemma gridOne {h r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) : 1 ≤ FP53.value h r := by
  unfold FP53.value
  have a : (0:ℤ) ≤ ⌊r/h⌋ := Int.floor_nonneg.mpr (div_nonneg hr hh)
  simpa using zpow_le_zpow_right₀ (show (1:ℝ) ≤ 1+h by linarith) a

end Setup
end CentE
end
end
namespace CentG
structure Board (I : Type) [Fintype I] (n : ℕ) where
  B : I → Finset (Fin n)
  H : I → Finset (Fin n)
  sub : ∀ i, H i ⊆ B i
  dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint B
  allB : univ.biUnion B = univ
end CentG

section
/- CENT07, CENT10 and CENT11 by Rafael Jerônimo de Lima e Silva and Codex. Selected source for the discrete calibration environment. -/
open Finset
open scoped Classical
noncomputable section
namespace CentC
variable {V Ω : Type} [DecidableEq V] [Fintype Ω]
def count (A : Ω → Prop) := ∑ w, hit (A w)

omit [DecidableEq V] in
theorem orbit (W : Finset V) (C : Ω → Prop) (test : Ω → V → Prop)
    (z : V) (_hz : z ∈ W) (k : ℝ)
    (const : ∀ w, C w → ∑ x ∈ W, hit (test w x) = k)
    (exchange : ∀ x ∈ W, ∃ e : Equiv.Perm Ω,
      ∀ w, (C w ∧ test w x) ↔ (C (e w) ∧ test (e w) z)) :
    W.card * count (fun w => C w ∧ test w z) = k * count C := by
  have eq (x) (hx : x ∈ W) :
      count (fun w => C w ∧ test w x) = count (fun w => C w ∧ test w z) := by
    obtain ⟨e,h⟩ := exchange x hx
    exact Fintype.sum_equiv e _ _ fun w => congrArg hit (propext (h w))
  calc
    _ = ∑ x ∈ W, count (fun w => C w ∧ test w x) := by
      rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
    _ = _ := by
      unfold count
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun w _ => ?_
      by_cases h : C w
      · simpa [h,hit] using const w h
      · simp [h,hit]

structure Shuffle (B : Finset V) (f : Ω → Equiv.Perm V) : Prop where
  perm : ∀ w, B.image (f w) = B
  swap : ∀ x ∈ B, ∀ z ∈ B, ∃ e : Equiv.Perm Ω, ∀ w v, f (e w) v = f w (Equiv.swap x z v)

theorem palette {B : Finset V} (f : Ω → Equiv.Perm V) (law : Shuffle B f)
    (A : Finset V) (C : Ω → Prop) (D : Finset V) (inside : D ⊆ B)
    (fixed : ∀ w, C w → ∀ x ∈ D, f w x ∈ A)
    (stable : ∀ w w', (∀ x ∈ D, f w x = f w' x) → (C w ↔ C w'))
    (z : V) (hz : z ∈ B \ D) :
    ((B \ D).card : ℝ) * count (fun w => C w ∧ f w z ∈ A) =
      (((B ∩ A).card : ℝ) - D.card) * count C := by
  refine orbit (B \ D) C (fun w x => f w x ∈ A) z hz _ ?_ ?_
  · intro w hw
    have total : ∑ x ∈ B, hit (f w x ∈ A) = ((B ∩ A).card : ℝ) := by
      have h := sum_image (f := fun x => hit (x ∈ A)) (s := B) (f w).injective.injOn
      rw [law.perm w] at h
      rw [← h,hits]
      simp [filter_mem_eq_inter]
    have co := sum_sdiff inside (f := fun x => hit (f w x ∈ A))
    have one : ∑ x ∈ D, hit (f w x ∈ A) = (D.card : ℝ) := by
      unfold hit
      apply Eq.trans (b := ∑ _x ∈ D, (1:ℝ))
      · exact sum_congr rfl fun x hx => if_pos (fixed w hw x hx)
      · simp
    rw [one,total] at co
    exact eq_sub_of_add_eq co
  · intro x hx
    obtain ⟨e,he⟩ := law.swap x (mem_sdiff.mp hx).1 z (mem_sdiff.mp hz).1
    refine ⟨e, fun w => ?_⟩
    have hs := stable w (e w) (fun v hv => by
      rw [he,Equiv.swap_apply_of_ne_of_ne (fun eq : v = x => (mem_sdiff.mp hx).2 (eq ▸ hv))
        (fun eq : v = z => (mem_sdiff.mp hz).2 (eq ▸ hv))])
    rw [hs,he,Equiv.swap_apply_right]

theorem first {B : Finset V} (f : Ω → Equiv.Perm V) (law : Shuffle B f)
    (A : Finset V) (x : V) (hx : x ∈ B) :
    B.card * count (fun w => f w x ∈ A) =
      ((B ∩ A).card:ℝ) * Fintype.card Ω := by
  have h := palette f law A (fun _ => True) ∅ (empty_subset _)
    (by simp) (by simp) x (by simpa using hx)
  have one : count (fun _ : Ω => True) = (Fintype.card Ω:ℝ) := by simp [count,hit]
  rw [one] at h
  simpa only [sdiff_empty,card_empty,Nat.cast_zero,sub_zero,true_and] using h

theorem pair {B : Finset V} (f : Ω → Equiv.Perm V) (law : Shuffle B f)
    (R : V → V → Prop) (D : Finset V) (one : ∀ i ∈ B,
      ∑ j ∈ B, hit (R i j) = hit (i ∈ D)) (no : ∀ i, ¬R i i)
    (x y : V) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) :
    (B.card : ℝ) * (B.erase x).card * count (fun w => R (f w x) (f w y)) =
      ((B ∩ D).card:ℝ) * Fintype.card Ω := by
  let C (w : Ω) := f w x ∈ D
  have inside (w) : f w x ∈ B := law.perm w ▸ mem_image_of_mem (f w) hx
  have total (w) : ∑ z ∈ B.erase x, hit (R (f w x) (f w z)) = hit (C w) := by
    have h := sum_image (f := fun j => hit (R (f w x) j)) (s := B) (f w).injective.injOn
    rw [law.perm w,one _ (inside w),← sum_erase_add _ _ hx] at h
    simpa [hit,no,C] using h.symm
  have sub (w) (hw : R (f w x) (f w y)) : C w := by
    by_contra h
    have z := single_le_sum (s := B.erase x) (f := fun z => hit (R (f w x) (f w z)))
      (fun _ _ => by unfold hit;split <;> norm_num) (mem_erase.mpr ⟨ne.symm,hy⟩)
    rw [total] at z
    norm_num [hit,hw,h] at z
  have p := orbit (B.erase x) C (fun w z => R (f w x) (f w z)) y
    (mem_erase.mpr ⟨ne.symm,hy⟩) 1 (fun w h => by rw [total]; exact if_pos h) (by
      intro z hz
      obtain ⟨e,he⟩ := law.swap z (mem_erase.mp hz).2 y hy
      refine ⟨e,fun w => ?_⟩
      simp only [C,he,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne
        (mem_erase.mp hz).1.symm ne])
  have replace : (fun w => C w ∧ R (f w x) (f w y)) = fun w => R (f w x) (f w y) :=
    funext fun w => propext ⟨And.right,fun h => ⟨sub w h,h⟩⟩
  rw [replace,one_mul] at p
  rw [mul_assoc,p]
  exact first f law D x hx

theorem column {B : Finset V} (f : Ω → Equiv.Perm V) (law : Shuffle B f)
    (A D : Finset V) (C : Ω → Prop) (inside : D ⊆ B)
    (fixed : ∀ w, C w → ∀ x ∈ D, f w x ∈ A)
    (stable : ∀ w w', (∀ x ∈ D, f w x = f w' x) → (C w ↔ C w'))
    (z : V) (hz : z ∈ B \ D) (useZ : Ω → Prop) (mask : ∀ w, useZ w → f w z ∈ A)
    (t : ℝ) (room : ((B ∩ A).card:ℝ) ≤ t * B.card) (ht : t ≤ 1) :
    count (fun w => C w ∧ useZ w) ≤ t * count C := by
  have hp : (0:ℝ) < (B \ D).card := by exact_mod_cast card_pos.mpr ⟨z,hz⟩
  apply le_of_mul_le_mul_left _ hp
  have le : count (fun w => C w ∧ useZ w) ≤ count (fun w => C w ∧ f w z ∈ A) := by
    apply sum_le_sum
    intro w _
    unfold hit
    split_ifs <;> norm_num
    grind
  refine (mul_le_mul_of_nonneg_left le hp.le).trans ?_
  rw [palette f law A C D inside fixed stable z hz,← mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · have co : ((B \ D).card:ℝ) + D.card = B.card := by exact_mod_cast card_sdiff_add_card_eq_card inside
    rw [← co,mul_add] at room
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) D.card) ht]
  · unfold count
    exact sum_nonneg fun _ _ => by unfold hit;split <;> norm_num
end CentC
end
open CentD CentC Finset
open scoped Classical
noncomputable section
namespace CentFBlocks
variable {I J : Type} [Fintype I] [DecidableEq I] {X : I → Type}
  [∀ i, Fintype (X i)]

def law (p : ∀ i, X i → ℝ) (ω : ∀ i, X i) := ∏ i, p i (ω i)

theorem norm (p : ∀ i, X i → ℝ) (one : ∀ i, ∑ x, p i x = 1) :
    ∑ ω, law p ω = 1 := by
  simp [law,←Fintype.prod_sum p,one]

def diff (f : ∀ i, X i → ℝ) (μ : I → ℝ) (ω : ∀ i, X i) :=
  ∑ i, (f i (ω i) - μ i)

end CentFBlocks
end
noncomputable section
namespace CentF
variable {V : Type}
structure Distinct (S Y Z T : Finset V) : Prop where
  sy : Disjoint S Y
  sz : Disjoint S Z
  st : Disjoint S T
  yz : Disjoint Y Z
  yt : Disjoint Y T
  zt : Disjoint Z T
structure Palette (I : Type) (n : ℕ) where
  S : Finset (Fin n)
  Y : Finset (Fin n)
  Z : Finset (Fin n)
  T : Finset (Fin n)
  e : I × Bool ≃ ↥T

end CentF
end
section

/- CENT10. Rafael Jerônimo de Lima e Silva with Codex.
   Integral global quotas in arbitrary blocks, with weighted packet sizes. -/
open Finset
open scoped Classical
noncomputable section
namespace CentFQuota
variable {I J V : Type} [DecidableEq I] [DecidableEq J] [DecidableEq V]

theorem round (B : Finset I) (u : I → ℕ) (n k : ℕ)
    (h : ∑ i ∈ B, u i = n) (hn : 0 < n) :
    ∃ q : I → ℕ, ∑ i ∈ B, q i = k ∧ ∀ i,
      q i * n ≤ k*u i + n ∧ k*u i ≤ q i*n + n := by
  let a (i) := k*u i/n
  have small (i) : a i*n ≤ k*u i := Nat.div_mul_le_self _ _
  have high (i) : k*u i ≤ a i*n+n := by
    have t := Nat.div_add_mod (k*u i) n
    rw [Nat.mul_comm n] at t
    have r := Nat.mod_lt (k*u i) hn
    unfold a
    omega
  have x := sum_le_sum (s := B) fun i _ => small i
  rw [←sum_mul,←mul_sum,h] at x
  have low := Nat.le_of_mul_le_mul_right x hn
  have y := sum_le_sum (s := B) fun i _ => high i
  rw [←mul_sum,h,sum_add_distrib,←sum_mul,sum_const,smul_eq_mul,←add_mul] at y
  have large := Nat.le_of_mul_le_mul_right y hn
  obtain ⟨S,hS,c⟩ := exists_subset_card_eq (show k - ∑ i ∈ B, a i ≤ B.card by omega)
  refine ⟨fun i => a i + if i ∈ S then 1 else 0,?_,fun i => ?_⟩
  · rw [sum_add_distrib,sum_boole,show (B.filter fun i => i ∈ S) = S by
      ext i;exact mem_filter.trans (and_iff_right_of_imp fun e => hS e),c]
    simp only [Nat.cast_id]
    omega
  · have l := small i
    have r := high i
    by_cases a : i ∈ S <;> simp only [a,if_false,if_true,Nat.add_mul,Nat.zero_mul,Nat.one_mul] <;> omega

omit [DecidableEq J] in
theorem packets (B : Finset I) (u w : I → ℕ) (T : Finset J) (k d : J → ℕ)
    (n : ℕ) (h : ∑ i ∈ B, u i = n) (hn : 0 < n)
    (space : 1000*(∑ j ∈ T, d j * k j) ≤ 490*n)
    (wide : ∀ i ∈ B, 1000*(w i + ∑ j ∈ T, d j) ≤ u i) :
    ∃ q : J → I → ℕ, (∀ j, ∑ i ∈ B, q j i = k j) ∧
      (∀ j i, q j i*n ≤ k j*u i+n ∧ k j*u i ≤ q j i*n+n) ∧
      ∀ i ∈ B, 1000*(w i + ∑ j ∈ T, d j * q j i) ≤ 491*u i := by
  choose q hq est using fun j => round B u n (k j) h hn
  refine ⟨q,hq,est,fun i hi => ?_⟩
  have e (j) (_ : j ∈ T) : d j*q j i*n ≤ d j*k j*u i+d j*n := by
    simpa only [Nat.mul_add,←Nat.mul_assoc] using Nat.mul_le_mul_left (d j) (est j i).1
  have b := sum_le_sum e
  rw [sum_add_distrib,←sum_mul,←sum_mul,←sum_mul] at b
  apply Nat.le_of_mul_le_mul_right _ hn
  linarith only [Nat.mul_le_mul_right (u i) space,Nat.mul_le_mul_right n (wide i hi),b]

omit [DecidableEq I] in
theorem realize (S : Finset V) (T : Finset J) (g : J → ℕ)
    (space : ∑ j ∈ T, g j ≤ S.card) :
    ∃ U : J → Finset V, (∀ j ∈ T, U j ⊆ S ∧ (U j).card = g j) ∧
      (T : Set J).PairwiseDisjoint U := by
  induction T using Finset.induction_on generalizing S with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert a T ha ih =>
    rw [sum_insert ha] at space
    obtain ⟨A,asub,ac⟩ := exists_subset_card_eq (show g a ≤ S.card by omega)
    obtain ⟨U,c,p⟩ := ih (S \ A) (by rw [card_sdiff_of_subset asub,ac];omega)
    let F := fun j => if j = a then A else U j
    have old (j) (h : j ∈ T) : F j = U j := if_neg (by rintro rfl;contradiction)
    have dis (j) (h : j ∈ T) : Disjoint A (U j) :=
      Finset.disjoint_left.mpr fun _ x y => (mem_sdiff.mp ((c j h).1 y)).2 x
    refine ⟨F,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with e|h
      · subst j;simpa [F] using And.intro asub ac
      rw [old j h]
      exact ⟨(c j h).1.trans sdiff_subset,(c j h).2⟩
    · intro j hj k hk ne
      change Disjoint (F j) (F k)
      rcases mem_insert.mp hj with rfl|jT <;> rcases mem_insert.mp hk with rfl|kT
      · contradiction
      · rw [old k kT]
        simpa [F] using dis k kT
      · rw [old j jT]
        simpa [F] using (dis j jT).symm
      · rw [old j jT,old k kT]
        exact p jT kT ne

theorem palettes (B : Finset I) (U P : I → Finset V)
    (T : Finset J) (k d : J → ℕ) (n : ℕ) (hn : 0 < n)
    (h : ∑ i ∈ B, (U i).card = n)
    (sub : ∀ i ∈ B, P i ⊆ U i)
    (space : 1000*(∑ j ∈ T, d j * k j) ≤ 490*n)
    (wide : ∀ i ∈ B, 1000*((P i).card + ∑ j ∈ T, d j) ≤ (U i).card) :
    ∃ (q : J → I → ℕ) (F : I → J → Finset V),
      (∀ j, ∑ i ∈ B, q j i = k j) ∧
      (∀ j i, q j i*n ≤ k j*(U i).card+n ∧ k j*(U i).card ≤ q j i*n+n) ∧
      ∀ i ∈ B, (∀ j ∈ T, F i j ⊆ U i \ P i ∧ (F i j).card = d j*q j i) ∧
        (T : Set J).PairwiseDisjoint (F i) ∧
        1000*((P i).card + (T.biUnion (F i)).card) ≤ 491*(U i).card := by
  obtain ⟨q,eq,rd,cap⟩ := packets B (fun i => (U i).card) (fun i => (P i).card)
    T k d n h hn space wide
  have ex (i) : ∃ F : J → Finset V, i ∈ B →
      (∀ j ∈ T, F j ⊆ U i \ P i ∧ (F j).card = d j*q j i) ∧
        (T : Set J).PairwiseDisjoint F ∧
        1000*((P i).card + (T.biUnion F).card) ≤ 491*(U i).card := by
    by_cases hi : i ∈ B
    · have c := cap i hi
      obtain ⟨F,e,p⟩ := realize (U i \ P i) T (fun j => d j*q j i)
        (by rw [card_sdiff_of_subset (sub i hi)]; omega)
      refine ⟨F,fun _ => ⟨e,p,?_⟩⟩
      rw [card_biUnion p,sum_congr rfl (fun j hj => (e j hj).2)]
      exact c
    · exact ⟨fun _ => ∅,fun hi' => False.elim (hi hi')⟩
  choose F u using ex
  exact ⟨q,F,eq,rd,u⟩

theorem size (k r b t n : ℕ) (hk : 64*k ≤ 31*n)
    (hb : 1000*b ≤ n+1000) (large : 8000*(t+5) ≤ n) (hr : 7*r ≤ k) :
    1000*((k-7*r+b)+(2*r+b)+(2*r+2*b)+2*r+b+t) ≤ 490*n := by
  omega

end CentFQuota
end
end
section

/- CENT10. Rafael Jerônimo de Lima e Silva with Codex.
   Single and double palette membership under the actual independent permutation law. -/
open CentD CentC Finset
open scoped Classical
noncomputable section
namespace CentFInclusion
variable {V : Type} [Fintype V] [DecidableEq V]

theorem natural : Shuffle (univ : Finset V) (fun w : Equiv.Perm V => w) := by
  constructor
  · intro w
    ext x
    simp
  · intro x _ y _
    let g := fun q : Equiv.Perm V => (Equiv.swap x y).trans q
    have inv : Function.Involutive g := by
      intro q
      ext z
      simp [g]
    exact ⟨⟨g,g,inv,inv⟩,fun _ _ => rfl⟩

theorem ordered (x y : V) (ne : x ≠ y) (A B : Finset V) :
    (Fintype.card V:ℝ) * (Fintype.card V-1:ℝ) *
        count (fun q : Equiv.Perm V => q x ∈ A ∧ q y ∈ B) =
      ((A.card:ℝ)*B.card - (A ∩ B).card)*Fintype.card (Equiv.Perm V) := by
  let R := fun z (q : Equiv.Perm V) => q x ∈ A ∧ q z ∈ B
  let S := (univ : Finset V).erase x
  have h (z) (hz : z ∈ S) : count (R z) = count (R y) := by
    obtain ⟨e,u⟩ := natural.swap z (mem_univ _) y (mem_univ _)
    unfold count
    apply Fintype.sum_equiv e
    intro q
    unfold R
    rw [u q x,u q y,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hz).1.symm ne]
  have j (q : Equiv.Perm V) :
      (∑ z ∈ S, hit (R z q)) + hit (q x ∈ A ∩ B) = hit (q x ∈ A)*B.card := by
    by_cases a : q x ∈ A
    · have t : ∑ z, hit (q z ∈ B) = (B.card:ℝ) := by
        rw [Fintype.sum_equiv q (fun z => hit (q z ∈ B)) (fun v => hit (v ∈ B)) (fun _ => rfl)]
        rw [hits];simp
      have u := sum_erase_add (univ : Finset V) (fun z => hit (q z ∈ B)) (mem_univ x)
      simpa only [S,R,a, mem_inter,true_and,show hit True = 1 by simp [hit], one_mul] using u.trans t
    · simp [R,a,hit]
  have u := sum_congr (s₁ := univ) rfl fun q _ => j q
  rw [sum_add_distrib,sum_comm,←sum_mul] at u
  change (∑ z ∈ S, count (R z)) + count (fun q : Equiv.Perm V => q x ∈ A ∩ B) =
    count (fun q : Equiv.Perm V => q x ∈ A)*B.card at u
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul] at u
  have sz : (S.card:ℝ) = Fintype.card V - (1:ℝ) := by
    have hi : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    rw [show S.card = Fintype.card V-1 by simp [S,card_erase_of_mem],
      Nat.cast_sub hi,Nat.cast_one]
  rw [sz] at u
  have m (W : Finset V) : (Fintype.card V:ℝ) *
      count (fun q : Equiv.Perm V => q x ∈ W) = W.card * (Fintype.card (Equiv.Perm V):ℝ) := by
    simpa using CentC.first _ natural W x (mem_univ _)
  change _ * _ * count (R y) = _
  linarith only [congrArg (fun a : ℝ => (Fintype.card V:ℝ) * a) u,
    congrArg (fun a : ℝ => a*B.card) (m A),m (A ∩ B)]

def uniform (W : Type) [Fintype W] (_w : W) : ℝ := 1/Fintype.card W

theorem unit (W : Type) [Fintype W] [Nonempty W] : ∑ w, uniform W w = 1 := by
  simp [uniform, (show (Fintype.card W:ℝ) ≠ 0 by positivity)]

theorem firstMass (x : V) (A : Finset V) :
    mass (uniform (Equiv.Perm V)) (fun q => q x ∈ A) =
      A.card / (Fintype.card V:ℝ) := by
  have t := CentC.first _ natural A x (mem_univ _)
  simp only [univ_inter,card_univ] at t
  have : Nonempty V := ⟨x⟩
  unfold mass uniform
  rw [←mul_sum]
  unfold count at t
  field_simp
  linarith

theorem twoMass (x y : V) (ne : x ≠ y) (A B : Finset V) :
    mass (uniform (Equiv.Perm V)) (fun q => q x ∈ A ∧ q y ∈ B) =
      ((A.card:ℝ)*B.card - (A ∩ B).card) / (Fintype.card V * (Fintype.card V-1:ℝ)) := by
  have c := card_le_univ ({x,y} : Finset V)
  simp [ne] at c
  have p : (1:ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  have t := ordered x y ne A B
  have : Nonempty V := ⟨x⟩
  unfold mass uniform
  rw [←mul_sum]
  unfold count at t
  have h : 0 < (Fintype.card V:ℝ)-1 := by linarith
  field_simp
  linarith

theorem pairError (x y : V) (ne : x ≠ y) (A B : Finset V) :
    |mass (uniform (Equiv.Perm V)) (fun q => q x ∈ A ∧ q y ∈ B) -
      (A.card/(Fintype.card V:ℝ))*(B.card/(Fintype.card V:ℝ))| ≤
      1/(Fintype.card V-1:ℝ) := by
  have c := card_le_univ ({x,y} : Finset V)
  simp [ne] at c
  have p : (1:ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  have h : 0 < (Fintype.card V:ℝ)-1 := by linarith
  have : Nonempty V := ⟨x⟩
  have le (T : Finset V) : (T.card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
  have ab := mul_le_mul (le A) (le B) (Nat.cast_nonneg B.card) (by positivity)
  have t := mul_le_mul_of_nonneg_right (le (A ∩ B)) (Nat.cast_nonneg (Fintype.card V))
  rw [twoMass x y ne,abs_le]
  constructor <;> field_simp <;> nlinarith [Nat.cast_nonneg (α := ℝ) (A ∩ B).card,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) (Nat.cast_nonneg (α := ℝ) B.card)]


variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]

def product (p : ∀ i, X i → ℝ) (w : ∀ i, X i) := ∏ i, p i (w i)
def coord (i : I) (A : X i → Prop) (j : I) (x : X j) :=
  if h : j = i then hit (A (h ▸ x)) else 1

theorem factor (p f : ∀ i, X i → ℝ) :
    ∑ w, product p w * (∏ i, f i (w i)) = ∏ i, ∑ x, p i x*f i x := by
  simp [product,←prod_mul_distrib,Fintype.prod_sum]

omit [∀ i, Fintype (X i)] in
theorem indicator (i : I) (A : X i → Prop) (w : ∀ i, X i) :
    ∏ j, coord i A j (w j) = hit (A (w i)) := by
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · simp [coord]
  · intro j _ ne; simp [coord,ne]

theorem single (p : ∀ i, X i → ℝ) (one : ∀ i, ∑ x, p i x = 1) (i : I) (A : X i → Prop) :
    mass (product p) (fun w => A (w i)) = mass (p i) A := by
  have h := factor p (coord i A)
  simp_rw [indicator] at h
  rw [prod_eq_single_of_mem i (mem_univ _)] at h
  · simpa [coord,mass] using h
  · intro j _ ne; simp [coord,ne,one]

theorem separate (p : ∀ i, X i → ℝ) (one : ∀ i, ∑ x, p i x = 1)
    (i j : I) (ne : i ≠ j) (A : X i → Prop) (B : X j → Prop) :
    mass (product p) (fun w => A (w i) ∧ B (w j)) = mass (p i) A * mass (p j) B := by
  have h := factor p fun k x => coord i A k x * coord j B k x
  have andH (w : ∀ k, X k) : hit (A (w i))*hit (B (w j)) = hit (A (w i) ∧ B (w j)) := by
    unfold hit;split <;> split <;> simp_all only [and_true, and_false,
      if_true,if_false,mul_zero,mul_one]
  simp_rw [prod_mul_distrib,indicator,andH] at h
  unfold mass
  apply h.trans
  rw [←prod_erase_mul _ _ (mem_univ j),prod_eq_single_of_mem i (mem_erase.mpr ⟨ne,mem_univ _⟩)]
  · simp [coord,ne,ne.symm]
  · intro k hk neq
    simp [coord,neq,(mem_erase.mp hk).1,one]


theorem proportion (a n m K d t : ℝ) (hn : 0 < n) (hm : 0 < m)
    (ha : 0 ≤ a) (hi : a ≤ n) (hK : 0 ≤ K)
    (err : |t*n - a*(m+K)| ≤ d*n) :
    |t/m - a/n| ≤ (d+K)/m := by
  rw [abs_le]
  obtain ⟨l,u⟩ := abs_le.mp err
  constructor <;> field_simp <;> nlinarith

theorem adjusted (x y : V) (ne : x ≠ y) (A B : Finset V)
    (p q ε η : ℝ) (hp : |p| ≤ 1)
    (hx : |A.card/(Fintype.card V:ℝ)-p| ≤ ε)
    (hy : |B.card/(Fintype.card V:ℝ)-q| ≤ η) :
    |mass (uniform (Equiv.Perm V)) (fun w => w x ∈ A ∧ w y ∈ B) - p*q| ≤
      1/(Fintype.card V-1:ℝ)+ε+η := by
  have : Nonempty V := ⟨x⟩
  have u : |B.card/(Fintype.card V:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast card_le_univ B)
  rw [add_assoc]
  apply (abs_sub_le _ _ _).trans (add_le_add (pairError x y ne A B) ?_)
  apply (abs_sub_le _ (p*(B.card/(Fintype.card V:ℝ))) _).trans
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
  have t := mul_le_mul hx u (abs_nonneg _) ((abs_nonneg _).trans hx)
  have z := mul_le_mul hp hy (abs_nonneg _) zero_le_one
  linarith

end CentFInclusion
end
end
section

/- CENT10. Rafael Jerônimo de Lima e Silva with Codex.
   Turn good block tests into actual palette regularity, including prescribed labels. -/
open Finset CentC CentD CentE
open scoped Classical
noncomputable section
namespace CentFRegular
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
variable {n : ℕ}

def occ (A : ∀ i, X i → Finset (Fin n)) (M : Finset (Fin n)) (i : I) (x : X i) : ℝ :=
  ((A i x ∩ M).card:ℝ)

def expected (p : ∀ i, X i → ℝ) (A : ∀ i, X i → Finset (Fin n))
    (M : Finset (Fin n)) (i : I) := ∑ x, p i x * occ A M i x

def join (A : ∀ i, X i → Finset (Fin n)) (w : ∀ i, X i) := univ.biUnion fun i => A i (w i)

omit [Fintype I] [DecidableEq I] in
theorem incidence (p : ∀ i, X i → ℝ) (A : ∀ i, X i → Finset (Fin n))
    (B : I → Finset (Fin n)) (sub : ∀ i x, A i x ⊆ B i)
    (M : Finset (Fin n)) (i : I) :
    expected p A M i = ∑ y ∈ B i ∩ M, mass (p i) (fun x => y ∈ A i x) := by
  unfold expected mass
  rw [sum_comm (s := B i ∩ M)]
  apply sum_congr rfl
  intro x _
  rw [←mul_sum,hits]
  have e : ((B i ∩ M).filter fun y => y ∈ A i x) = A i x ∩ M := by
    ext y
    simp only [mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub i x h.1,h.2⟩,h.1⟩⟩
  simp only [e,occ]


omit [DecidableEq I] in
theorem splice (B : I → Finset (Fin n)) (dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint B)
    (M : Finset (Fin n)) :
    ((univ.biUnion B ∩ M).card:ℝ) = ∑ i, ((B i ∩ M).card:ℝ) := by
  have e : univ.biUnion B ∩ M = univ.biUnion (fun i => B i ∩ M) := by
    ext x
    simp [and_comm]
  have h : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => B i ∩ M) :=
    fun i a j b t => (dis a b t).mono inter_subset_left inter_subset_left
  rw [e,card_biUnion h,Nat.cast_sum]

omit [DecidableEq I] in
theorem mix (p : ∀ i, X i → ℝ) (A : ∀ i, X i → Finset (Fin n))
    (B : I → Finset (Fin n)) (sub : ∀ i x, A i x ⊆ B i)
    (dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint B) (all : univ.biUnion B = univ)
    (a : ℝ) (cost : I → Fin n → ℝ)
    (err : ∀ i, ∀ x ∈ B i, |mass (p i) (fun z => x ∈ A i z) - a| ≤ cost i x)
    (M : Finset (Fin n)) :
    |(∑ i, expected p A M i) - a*M.card| ≤ ∑ i, ∑ x ∈ B i, cost i x := by
  have c := splice B dis M
  rw [all,univ_inter] at c
  rw [c,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  rw [incidence p A B sub,mul_comm a,←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun x h => err i x (mem_inter.mp h).1).trans
  exact sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun x h _ => (abs_nonneg _).trans (err i x h))


omit [DecidableEq I] in
theorem test (p : ∀ i, X i → ℝ) (A : ∀ i, X i → Finset (Fin n))
    (B : I → Finset (Fin n)) (sub : ∀ i x, A i x ⊆ B i)
    (dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint B) (all : univ.biUnion B = univ)
    (a : ℝ) (ha : 0 ≤ a) (cost : I → Fin n → ℝ)
    (err : ∀ i, ∀ x ∈ B i, |mass (p i) (fun z => x ∈ A i z) - a| ≤ cost i x)
    (M : Finset (Fin n)) (w : ∀ i, X i) (m ξ η : ℝ)
    (size : ((join A w).card:ℝ) = a*n)
    (freq : |(M.card:ℝ) - m*n| ≤ ξ)
    (good : |CentFBlocks.diff (occ A M) (expected p A M) w| ≤ η) :
    |((join A w ∩ M).card:ℝ) - m*(join A w).card| ≤
      η + (∑ i, ∑ x ∈ B i, cost i x) + a*ξ := by
  have h : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => A i (w i)) :=
    fun i hi j hj ne => (dis hi hj ne).mono (sub i _) (sub j _)
  have eq := splice (fun i => A i (w i)) h M
  rw [size]
  unfold join
  rw [eq]
  unfold CentFBlocks.diff occ at good
  rw [sum_sub_distrib] at good
  apply (abs_sub_le _ (a*M.card) _).trans
  apply add_le_add
  · exact (abs_sub_le _ _ _).trans (add_le_add good (mix p A B sub dis all a cost err M))
  · rw [mul_left_comm m a _,←mul_sub,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left freq ha

omit [DecidableEq I] in
theorem regular (p : ∀ i, X i → ℝ) (A : ∀ i, X i → Finset (Fin n))
    (B : I → Finset (Fin n)) (sub : ∀ i x, A i x ⊆ B i)
    (dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint B) (all : univ.biUnion B = univ)
    (a : ℝ) (ha : 0 ≤ a) (cost : I → Fin n → ℝ)
    (err : ∀ i, ∀ x ∈ B i, |mass (p i) (fun z => x ∈ A i z) - a| ≤ cost i x)
    (G : Fin n → Finset (Fin n)) (w : ∀ i, X i) (q ξ η : ℝ)
    (size : ((join A w).card:ℝ) = a*n)
    (reg : Regular G univ q ξ)
    (good : ∀ M : Finset (Fin n), ((∃ x, M = G x) ∨ (∃ x y, x ≠ y ∧ M = G x ∩ G y)) →
      |CentFBlocks.diff (occ A M) (expected p A M) w| ≤ η) :
    Regular G (join A w) q (η + (∑ i, ∑ x ∈ B i, cost i x) + a*ξ) := by
  simp only [Regular,univ_inter,card_univ,Fintype.card_fin] at reg
  exact ⟨fun x => test p A B sub dis all a ha cost err _ w q ξ η size (reg.1 x)
    (good _ (Or.inl ⟨x,rfl⟩)), fun x y ne => test p A B sub dis all a ha cost err _
      w _ ξ η size (reg.2 x y ne) (good _ (Or.inr ⟨x,y,ne,rfl⟩))⟩

end CentFRegular
end
end
section
noncomputable section
open Finset CentC CentD CentFInclusion
open scoped Classical
namespace CentGMean

variable {V J : Type} [Fintype V] [Fintype J]

def visible (x y : J → V) (A : Finset V) (q : Equiv.Perm V) :=
  ∑ j, hit (q (x j) ∈ A ∧ q (y j) ∈ A)

theorem average (x y : J → V) (ne : ∀ j, x j ≠ y j) (A : Finset V) :
    ∑ q, uniform (Equiv.Perm V) q * visible x y A q =
    (Fintype.card J : ℝ) * ((A.card:ℝ)*(A.card-1:ℝ) /
      (Fintype.card V * (Fintype.card V-1:ℝ))) := by
  unfold visible
  simp only [mul_sum]
  rw [sum_comm]
  have h (j : J) : ∑ q, uniform (Equiv.Perm V) q *
      hit (q (x j) ∈ A ∧ q (y j) ∈ A) =
      (A.card:ℝ)*(A.card-1:ℝ)/(Fintype.card V * (Fintype.card V-1:ℝ)) := by
    simpa only [mass, inter_self, mul_sub, mul_one] using twoMass (x j) (y j) (ne j) A A
  simp only [h, sum_const, card_univ, nsmul_eq_mul]

theorem estimate (x y : J → V) (ne : ∀ j, x j ≠ y j) (A : Finset V)
    (p ε : ℝ) (hp : |p| ≤ 1) (ha : |A.card/(Fintype.card V:ℝ)-p| ≤ ε) :
    |(∑ q, uniform (Equiv.Perm V) q * visible x y A q) - Fintype.card J*p^2| ≤
      Fintype.card J * (1/(Fintype.card V-1:ℝ)+2*ε) := by
  rw [average x y ne, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  rcases isEmpty_or_nonempty J with h|hj
  · simp
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  obtain ⟨j⟩ := hj
  have b := adjusted (x j) (y j) (ne j) A A p p ε ε hp ha ha
  rw [twoMass _ _ (ne j), inter_self] at b
  rw [pow_two, mul_sub, mul_one]
  linarith

theorem blocks {I : Type} [Fintype I] (V J : I → Type)
    [∀ i, Fintype (V i)] [∀ i, Fintype (J i)]
    (x y : ∀ i, J i → V i) (ne : ∀ i j, x i j ≠ y i j) (A : ∀ i, Finset (V i))
    (p ε δ : ℝ) (hp : |p| ≤ 1) (ha : ∀ i, |(A i).card/(Fintype.card (V i):ℝ)-p| ≤ ε)
    (size : ∀ i, 1/(Fintype.card (V i)-1:ℝ) ≤ δ) :
    |(∑ i, ∑ q, uniform (Equiv.Perm (V i)) q * visible (x i) (y i) (A i) q) -
      (∑ i, (Fintype.card (J i):ℝ))*p^2| ≤
      (∑ i, (Fintype.card (J i):ℝ))*(δ+2*ε) := by
  rw [sum_mul, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  exact (estimate (x i) (y i) (ne i) (A i) p ε hp (ha i)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (size i) le_rfl) (Nat.cast_nonneg _))

end CentGMean
end
end

end

section
/- CENT11 · Rafael Jerônimo de Lima e Silva with Codex.
   Block permutations run from labels to slots throughout. -/
open Finset CentC CentD CentE CentFInclusion
open scoped Classical
noncomputable section
namespace CentG
section
variable {V : Type} [Fintype V] [DecidableEq V] {l : ℕ} {T : Finset V}
variable (e : Fin l × Bool ≃ ↥T)

def mate (x y : V) : Prop :=
  ∃ a : Fin l × Bool, (e a).val = x ∧ (e (a.1,!a.2)).val = y

omit [Fintype V] [DecidableEq V] in
theorem flip (x y : V) : mate e x y ↔ mate e y x := by
  suffices h : ∀ x y, mate e x y → mate e y x from ⟨h x y,h y x⟩
  rintro _ _ ⟨⟨i,b⟩,rfl,rfl⟩
  exact ⟨(i,!b),rfl,by simp⟩

omit [Fintype V] [DecidableEq V] in
theorem loop (x : V) : ¬ mate e x x := by
  rintro ⟨⟨i,b⟩,rfl,h⟩
  have a := congrArg Prod.snd (e.injective (Subtype.ext h))
  cases b <;> contradiction

omit [Fintype V] [DecidableEq V] in
theorem firstSlot {x y : V} (h : mate e x y) : x ∈ T := by
  obtain ⟨a,rfl,_⟩ := h
  exact (e a).property

omit [DecidableEq V] in
theorem out (x : V) : ∑ y, hit (mate e x y) = hit (x ∈ T) := by
  by_cases h : x ∈ T
  · obtain ⟨⟨i,b⟩,eq⟩ := e.surjective ⟨x,h⟩
    have hx : x = (e (i,b)).val := congrArg Subtype.val eq.symm
    subst x
    rw [hits,show hit (_ ∈ T) = 1 from if_pos h]
    have s : (univ.filter (mate e (e (i,b)).val)) = {(e (i,!b)).val} := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨a,ha,rfl⟩
        rw [e.injective (Subtype.ext ha)]
      · rintro rfl; exact ⟨(i,b),rfl,rfl⟩
    simp [s]
  · have t (y) : ¬ mate e x y := fun g => h (firstSlot e g)
    simp [hit,t,h]

theorem price (x y : V) (ne : x ≠ y) :
    mass (uniform (Equiv.Perm V)) (fun w => mate e (w x) (w y)) =
      2*l / (Fintype.card V * (Fintype.card V-1:ℝ)) := by
  have c := card_le_univ ({x,y} : Finset V)
  simp [ne] at c
  have p : (1:ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  have t := CentC.pair _ natural (mate e) T (fun x _ => out e x) (loop e) x y
    (mem_univ _) (mem_univ _) ne
  have : Nonempty V := ⟨x⟩
  have sz : T.card = 2*l := by simpa [mul_comm] using (Fintype.card_congr e).symm
  simp only [univ_inter,card_erase_of_mem (mem_univ x),card_univ,
    Nat.cast_sub (Fintype.card_pos (α := V)),Nat.cast_one,sz,Nat.cast_mul,Nat.cast_ofNat] at t
  unfold mass uniform
  rw [←mul_sum]
  unfold count at t
  have h : 0 < (Fintype.card V:ℝ)-1 := by linarith
  field_simp
  linarith

theorem inside (A : Finset V) (sub : T ⊆ A) (x y z : V)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) :
    let U := fun w : Equiv.Perm V => mate e (w x) (w y)
    let p := uniform (Equiv.Perm V)
    mass p (fun w => U w ∧ w z ∈ A) =
      ((A.card:ℝ)-2)/(Fintype.card V-2:ℝ)*mass p U ∧
    ∀ t : ℝ, (A.card:ℝ) ≤ t*Fintype.card V → t ≤ 1 →
      mass p (fun w => U w ∧ w z ∈ A) ≤ t * mass p U := by
  intro U p
  have fixed : ∀ w, U w → ∀ a ∈ ({x,y} : Finset V), w a ∈ A := by
    intro w h a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact sub (firstSlot e h)
    exact sub (firstSlot e ((flip e _ _).mp h))
  have st : ∀ w w', (∀ a ∈ ({x,y} : Finset V), (w : Equiv.Perm V) a = w' a) →
      (U w ↔ U w') := by
    intro w w' h
    unfold U
    rw [h x (by simp),h y (by simp)]
  have hz : z ∈ (univ : Finset V) \ {x,y} := by simp [zx,zy]
  have s : ({x,y} : Finset V).card = 2 := by simp [xy]
  have d : ({x,y} : Finset V) ⊆ univ := subset_univ _
  have prob (A : Equiv.Perm V → Prop) : mass p A =
      1/(Fintype.card (Equiv.Perm V):ℝ)*count A := by rw [mass,count,mul_sum];rfl
  rw [prob,prob]
  constructor
  · have b := CentC.palette _ natural A U {x,y} d fixed st z hz
    have r : 2 < Fintype.card V := by
      have v := card_pos.mpr ⟨z,hz⟩
      rw [card_sdiff_of_subset d,s,card_univ] at v
      omega
    have r' : (2:ℝ) < Fintype.card V := by exact_mod_cast r
    rw [card_sdiff_of_subset d,card_univ,s,Nat.cast_sub r.le,univ_inter,Nat.cast_ofNat] at b
    rw [mul_left_comm,div_mul_eq_mul_div ((A.card:ℝ)-2)]
    congr 1
    rw [eq_div_iff (by linarith : (Fintype.card V:ℝ)-2 ≠ 0)]
    rw [mul_comm,b]
  intro t ht ht'
  rw [mul_left_comm t]
  exact mul_le_mul_of_nonneg_left (CentC.column _ natural A _ U d fixed st z hz
    (fun w => w z ∈ A) (fun _ h => h) t (by simpa using ht) ht') (by positivity)

def visible (G : Finset V) (w : Equiv.Perm V) :=
  (univ.filter fun i : Fin l => w.symm (e (i,true)) ∈ G ∧ w.symm (e (i,false)) ∈ G).card

theorem backwards (G : Finset V) :
    ∑ w, uniform (Equiv.Perm V) w * visible e G w =
    ∑ w, uniform (Equiv.Perm V) w * CentGMean.visible
      (fun i => (e (i,true)).val) (fun i => (e (i,false)).val) G w := by
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm V))
  intro w
  simp only [visible, CentGMean.visible,hits]
  unfold uniform
  congr 2
  apply congrArg Finset.card
  ext i
  simp only [mem_filter]
  rfl
end
section
variable {V : Type} [Fintype V] [dV : DecidableEq V] {l : ℕ} {T : Finset V}
variable (e : Fin l × Bool ≃ ↥T)

theorem visMean (G : Finset V) :
    (∑ w, uniform (Equiv.Perm V) w * visible e G w) = l *
      ((G.card:ℝ)*(G.card-1:ℝ) / (Fintype.card V * (Fintype.card V-1:ℝ))) := by
  have a (i : Fin l) : (e (i,true)).val ≠ (e (i,false)).val := by
    intro t;have h := e.injective (Subtype.ext t);simp at h
  rw [backwards]
  rw [show dV = (fun a b => Classical.propDecidable (a = b)) from Subsingleton.elim _ _]
  have h := CentGMean.average (fun x => (e (x,true)).val) (fun x => (e (x,false)).val) a G
  rw [Fintype.card_fin] at h
  exact h

theorem visApprox (G : Finset V) (p ε δ : ℝ) (hp : |p| ≤ 1)
    (localG : |G.card/(Fintype.card V:ℝ)-p| ≤ ε)
    (size : 1/(Fintype.card V-1:ℝ) ≤ δ) :
    |(∑ w, uniform (Equiv.Perm V) w * visible e G w) - l*p^2| ≤ l*(δ+2*ε) := by
  have a (i : Fin l) : (e (i,true)).val ≠ (e (i,false)).val := by
    intro t;have h := e.injective (Subtype.ext t);simp at h
  rw [backwards]
  rw [show dV = (fun a b => Classical.propDecidable (a = b)) from Subsingleton.elim _ _]
  have h := CentGMean.estimate (fun x => (e (x,true)).val) (fun x => (e (x,false)).val) a G p ε hp localG
  rw [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add size le_rfl) (by positivity))
end
abbrev Kind := Fin 5
def mult (j : Kind) : ℕ := if j = 3 then 2 else 1
def needs (k r b : ℕ) (j : Kind) : ℕ :=
  if j = 0 then k+b else if j = 1 then 2*r+b else if j = 2 then 2*r+2*b
  else if j = 3 then r else b

namespace Board
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (D : Board I n)

def free (i : I) := D.B i \ D.H i
abbrev V (i : I) := ↥(D.free i)
abbrev X (i : I) := Equiv.Perm (D.V i)
abbrev Draw := ∀ i, D.X i

def law (i : I) := uniform (D.X i)
omit [DecidableEq I] in
theorem norm (i : I) : ∑ w, D.law i w = 1 := CentFInclusion.unit _

structure Layout (k : Kind → ℕ) where
  q : Kind → I → ℕ
  F : I → Kind → Finset (Fin n)
  total : ∀ j, ∑ i, q j i = k j
  near : ∀ j i, q j i*n ≤ k j*(D.B i).card+n ∧ k j*(D.B i).card ≤ q j i*n+n
  places : ∀ i j, F i j ⊆ D.free i ∧ (F i j).card = mult j*q j i
  sep : ∀ i, (↑(univ : Finset Kind) : Set Kind).PairwiseDisjoint (F i)

omit [DecidableEq I] in
theorem width : ∑ i, (D.B i).card = n := by
  rw [←card_biUnion D.dis,D.allB,card_univ,Fintype.card_fin]

theorem shortLayout (k : Kind → ℕ) (hn : 0 < n)
    (a : 1000*(∑ j : Kind, mult j*k j) ≤ 490*n)
    (wide : ∀ i, 1000*((D.H i).card + 6) ≤ (D.B i).card) :
    ∃ L : D.Layout k, ∀ i,
      1000*((D.H i).card + (univ.biUnion (L.F i)).card) ≤ 491*(D.B i).card := by
  have u : (∑ j : Kind, mult j) = 6 := by decide
  obtain ⟨q,F,e,h,c⟩ := CentFQuota.palettes univ D.B D.H univ k mult n
    (by omega) D.width (fun i _ => D.sub i) a (by simp only [u];exact fun i _ => wide i)
  exact ⟨⟨q,F,e,h,fun i j => (c i (mem_univ _)).1 j (mem_univ _),
    fun i => (c i (mem_univ _)).2.1⟩,fun i => (c i (mem_univ _)).2.2⟩

namespace Layout
variable {D : Board I n} {k : Kind → ℕ} (L : D.Layout k)

def slots (j : Option Kind) (i : I) : Finset (Fin n) :=
  match j with
  | some c => L.F i c
  | none => univ.biUnion (L.F i)

def pocket (j : Option Kind) (i : I) : Finset (D.V i) :=
  (L.slots j i).subtype (· ∈ D.free i)

omit [DecidableEq I] in
theorem within (j) (i) : L.slots j i ⊆ D.free i := by
  cases j with
  | some c => exact (L.places i c).1
  | none =>
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact (L.places i j).1 hj

omit [DecidableEq I] in
theorem seats (j) (i) : (L.pocket j i).card = (L.slots j i).card := by
  rw [pocket,card_subtype,filter_mem_eq_inter,inter_eq_left.mpr (L.within j i)]

def back {i : I} (w : D.X i) (x : D.V i) : Fin n := (w.symm x).val
def chunk (j : Option Kind) (i : I) (w : D.X i) :=
  (L.pocket j i).image (back w) ∪ (if j = none then D.H i else ∅)
def paint (w : D.Draw) (j : Option Kind) := CentFRegular.join (L.chunk j) w

omit [DecidableEq I] in
theorem localMem (j) (i) (w : D.X i) (x : D.V i) :
    x.val ∈ L.chunk j i w ↔ w x ∈ L.pocket j i := by
  have h := (mem_sdiff.mp x.property).2
  unfold chunk
  rw [mem_union,mem_image]
  refine ⟨?_,fun t => Or.inl ⟨w x,t,by simp [back]⟩⟩
  rintro (⟨a,ha,he⟩|z)
  · have e : w.symm a = x := Subtype.ext he
    simpa [←e] using ha
  split at z
  · contradiction
  simp at z

omit [DecidableEq I] in
theorem sub (j) (i) (w : D.X i) : L.chunk j i w ⊆ D.B i := by
  intro x h
  rcases mem_union.mp h with h|h
  · obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp (w.symm a).property).1
  split at h
  · exact D.sub i h
  simp at h

theorem mem (w : D.Draw) (j) (i) (x : Fin n) (hx : x ∈ D.B i) :
    x ∈ L.paint w j ↔ x ∈ L.chunk j i (w i) := by
  refine ⟨fun h => ?_,fun h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩⟩
  obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp h
  have u : a = i := by
    by_contra ne
    exact Finset.disjoint_left.mp (D.dis ha (mem_univ _) ne) (L.sub _ _ _ ha') hx
  subst a
  exact ha'

theorem pulled (w : D.Draw) (j) (i) (x : D.V i) :
    x.val ∈ L.paint w j ↔ w i x ∈ L.pocket j i :=
  (L.mem w j i x.val (mem_sdiff.mp x.property).1).trans (L.localMem _ _ _ x)

omit [DecidableEq I] in
theorem chunkSize (j) (i) (w : D.X i) :
    (L.chunk (some j) i w).card = mult j*L.q j i := by
  have inj : Function.Injective (back w) :=
    fun _ _ h => w.symm.injective (Subtype.ext h)
  simp only [chunk,reduceCtorEq,if_false,union_empty,card_image_of_injective _ inj,L.seats]
  exact (L.places i j).2

omit [DecidableEq I] in
theorem card (w : D.Draw) (j) :
    (L.paint w (some j)).card = mult j * k j := by
  have h : (↑(univ : Finset I) : Set I).PairwiseDisjoint
      (fun i => L.chunk (some j) i (w i)) :=
    fun i a l b ne => (D.dis a b ne).mono (L.sub _ _ _) (L.sub _ _ _)
  rw [paint,CentFRegular.join,card_biUnion h]
  simp only [L.chunkSize,←mul_sum,L.total]

theorem different (w : D.Draw) (j l : Kind) (ne : j ≠ l) :
    Disjoint (L.paint w (some j)) (L.paint w (some l)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,a⟩ := mem_biUnion.mp hx
  have b := (L.mem w (some l) i x (L.sub _ _ _ a)).mp hy
  simp only [chunk,reduceCtorEq,if_false,union_empty,mem_image] at a b
  obtain ⟨r,hr,rfl⟩ := a
  obtain ⟨s,hs,he⟩ := b
  have : s = r := (w i).symm.injective (Subtype.ext he)
  subst s
  exact Finset.disjoint_left.mp (L.sep i (mem_univ _) (mem_univ _) ne)
    (mem_subtype.mp hr) (mem_subtype.mp hs)

abbrev Index := Σ i, Fin (L.q 3 i)

omit [DecidableEq I] in
theorem countPairs : Fintype.card L.Index = k 3 := by
  simp only [Index,Fintype.card_sigma,Fintype.card_fin,L.total]

def seat (i : I) : Fin (L.q 3 i) × Bool ≃ ↥(L.pocket (some 3) i) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,L.seats]
    simp [slots,(L.places i 3).2,mult,mul_comm])

def label (w : D.Draw) (a : L.Index × Bool) : Fin n :=
  back (w a.1.1) (L.seat a.1.1 (a.1.2,a.2)).val

theorem inject (w : D.Draw) : Function.Injective (L.label w) := by
  rintro ⟨⟨i,a⟩,b⟩ ⟨⟨j,c⟩,d⟩ h
  change back (w i) (L.seat i (a,b)).val = back (w j) (L.seat j (c,d)).val at h
  have hi : i = j := by
    by_contra e
    unfold back at h
    have hi := (mem_sdiff.mp ((w i).symm (L.seat i (a,b)).val).property).1
    have hj := (mem_sdiff.mp ((w j).symm (L.seat j (c,d)).val).property).1
    exact Finset.disjoint_left.mp (D.dis (mem_univ _) (mem_univ _) e) hi (h.symm ▸ hj)
  subst j
  have t := (L.seat i).injective (Subtype.ext ((w i).symm.injective (Subtype.ext h)))
  cases t
  rfl

def lands (w : D.Draw) (a : L.Index × Bool) : ↥(L.paint w (some 3)) :=
  ⟨L.label w a, by
    apply (L.pulled w (some 3) a.1.1 ((w a.1.1).symm (L.seat a.1.1 (a.1.2,a.2)).val)).mpr
    rw [Equiv.apply_symm_apply]
    exact Subtype.property _⟩

def enumeration (w : D.Draw) : L.Index × Bool ≃ ↥(L.paint w (some 3)) :=
  Equiv.ofBijective (L.lands w) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => L.inject w (congrArg Subtype.val h),
      by rw [Fintype.card_prod,L.countPairs,Fintype.card_coe,L.card];simp [mult,mul_comm]⟩)

def palette (w : D.Draw) : CentF.Palette L.Index n :=
  ⟨L.paint w (some 0),L.paint w (some 1),L.paint w (some 2),L.paint w (some 3),
    L.enumeration w⟩

theorem distinct (w : D.Draw) :
    CentF.Distinct (L.palette w).S (L.palette w).Y (L.palette w).Z (L.palette w).T :=
  ⟨L.different w 0 1 (by decide),L.different w 0 2 (by decide),L.different w 0 3 (by decide),
   L.different w 1 2 (by decide),L.different w 1 3 (by decide),L.different w 2 3 (by decide)⟩
end Layout
end Board
namespace Board
namespace Layout
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {D : Board I n}
variable {k : Kind → ℕ} (L : D.Layout k)
def ask (w : D.Draw) (x y : Fin n) :=
  ∃ a : L.Index × Bool, ((L.palette w).e a).val = x ∧
    ((L.palette w).e (a.1,!a.2)).val = y

theorem unique (w : D.Draw) (x y : Fin n) (h : L.ask w x y) :
    ∃! a : L.Index × Bool, ((L.palette w).e a).val = x ∧
      ((L.palette w).e (a.1,!a.2)).val = y := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,h,fun b hb => L.inject w (hb.1.trans h.1.symm)⟩

theorem exactPair (w : D.Draw) (x y : Fin n) :
    L.ask w x y ↔ ∃ i, ∃ a b : D.V i, a.val = x ∧ b.val = y ∧
      mate (L.seat i) (w i a) (w i b) := by
  constructor
  · rintro ⟨⟨⟨i,a⟩,b⟩,rfl,rfl⟩
    exact ⟨i,(w i).symm (L.seat i (a,b)).val,(w i).symm (L.seat i (a,!b)).val,
      rfl,rfl,(a,b),by simp,by simp⟩
  · rintro ⟨i,a,b,rfl,rfl,⟨r,c⟩,h,h'⟩
    refine ⟨(⟨i,r⟩,c),?_,?_⟩
    · exact congrArg Subtype.val ((w i).symm_apply_eq.mpr h)
    exact congrArg Subtype.val ((w i).symm_apply_eq.mpr h')

theorem here (w : D.Draw) (i : I) (x y : D.V i) :
    L.ask w x.val y.val ↔ mate (L.seat i) (w i x) (w i y) := by
  rw [L.exactPair]
  refine ⟨?_,fun h => ⟨i,x,y,rfl,rfl,h⟩⟩
  rintro ⟨j,a,b,h,g,c⟩
  have eq : j = i := by
    by_contra ne
    exact Finset.disjoint_left.mp (D.dis (mem_univ _) (mem_univ _) ne)
      (mem_sdiff.mp a.property).1 (h.symm ▸ (mem_sdiff.mp x.property).1)
  subst j
  rw [Subtype.ext h,Subtype.ext g] at c
  exact c

theorem demand (i : I) (x y : D.V i) (ne : x ≠ y) :
    mass (CentFBlocks.law D.law) (fun w => L.ask w x.val y.val) =
      2 * L.q 3 i / (Fintype.card (D.V i) * (Fintype.card (D.V i)-1:ℝ)) := by
  simp_rw [L.here]
  exact (single D.law D.norm i (fun q => mate (L.seat i) (q x) (q y))).trans
    (price (L.seat i) x y ne)

theorem sameBlock (i : I) (x y z : D.V i) (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) :
    let π := CentFBlocks.law D.law
    let U := fun w => L.ask w x.val y.val
    let V := fun w => U w ∧ z.val ∈ L.paint w none
    mass π V = (((L.pocket none i).card:ℝ)-2)/(Fintype.card (D.V i)-2:ℝ)*mass π U ∧
    ∀ t : ℝ, ((L.pocket none i).card:ℝ) ≤ t*Fintype.card (D.V i) → t ≤ 1 →
      mass π V ≤ t * mass π U := by
  dsimp only
  simp_rw [L.here,L.pulled]
  have sub : L.pocket (some 3) i ⊆ L.pocket none i := fun _ h =>
    mem_subtype.mpr (mem_biUnion.mpr ⟨3,mem_univ _,mem_subtype.mp h⟩)
  have a := single D.law D.norm i (fun q => mate (L.seat i) (q x) (q y))
  have b := single D.law D.norm i (fun q => mate (L.seat i) (q x) (q y) ∧ q z ∈ L.pocket none i)
  unfold CentFBlocks.law
  unfold product at a b
  rw [a,b]
  exact inside (L.seat i) _ sub x y z xy zx zy

theorem otherBlock (i j : I) (ne : i ≠ j) (x y : D.V i) (z : D.V j) :
    let π := CentFBlocks.law D.law
    mass π (fun w => L.ask w x.val y.val ∧ z.val ∈ L.paint w none) =
      mass π (fun w => L.ask w x.val y.val) * ((L.pocket none j).card/(Fintype.card (D.V j):ℝ)) := by
  dsimp only
  simp_rw [L.here,L.pulled]
  have a := single D.law D.norm i (fun q => mate (L.seat i) (q x) (q y))
  have b := separate D.law D.norm i j ne (fun q => mate (L.seat i) (q x) (q y))
    (fun q => q z ∈ L.pocket none j)
  unfold CentFBlocks.law
  unfold product at a b
  rw [b,a]
  exact congrArg (fun u => mass (D.law i) (fun q => mate (L.seat i) (q x) (q y))*u) (firstMass z _)

omit [DecidableEq I] in
theorem pinned (w : D.Draw) (i : I) (z : Fin n) (hz : z ∈ D.H i) :
    z ∈ L.paint w none :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union.mpr (Or.inr (by simpa using hz))⟩

theorem inclusion (i : I) (x y : D.V i) (ne : x ≠ y) (j l : Option Kind) :
    let A := L.pocket j i
    let B := L.pocket l i
    mass (CentFBlocks.law D.law) (fun w => x.val ∈ L.paint w j ∧ y.val ∈ L.paint w l) =
      ((A.card:ℝ)*B.card - (A ∩ B).card) /
        (Fintype.card (D.V i) * (Fintype.card (D.V i)-1:ℝ)) := by
  simp_rw [L.pulled]
  exact (single D.law D.norm i (fun q => q x ∈ L.pocket j i ∧ q y ∈ L.pocket l i)).trans
    (twoMass _ _ ne _ _)

def seen (G : Finset (Fin n)) (i : I) (w : D.X i) : ℝ :=
  visible (L.seat i) (G.subtype (· ∈ D.free i)) w

theorem amount (G : Finset (Fin n)) (w : D.Draw) :
    (∑ i, L.seen G i (w i)) =
      ∑ a : L.Index, hit (((L.palette w).e (a,true)).val ∈ G ∧
        ((L.palette w).e (a,false)).val ∈ G) := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [seen,visible,hits]
  apply congrArg (fun S : Finset (Fin (L.q 3 i)) => (S.card:ℝ))
  ext a
  simp only [mem_filter,mem_subtype]
  rfl

theorem incidence (G : Finset (Fin n)) (w : D.Draw) :
    (∑ xy ∈ G ×ˢ G, hit (L.ask w xy.1 xy.2)) =
    2 * ∑ i, L.seen G i (w i) := by
  let P (a : L.Index × Bool) := (L.label w a, L.label w (a.1,!a.2))
  have t : (∑ xy ∈ G ×ˢ G, hit (L.ask w xy.1 xy.2)) =
      ∑ a, hit (P a ∈ G ×ˢ G) := by
    rw [hits,hits]
    apply congrArg Nat.cast
    symm
    apply card_bij (fun a _ => P a)
    · intro a ha
      simp only [mem_filter] at ha
      exact mem_filter.mpr ⟨ha.2,a,rfl,rfl⟩
    · intro a _ b _ he
      exact L.inject w (congrArg Prod.fst he)
    · rintro ⟨x,y⟩ h
      obtain ⟨hg,a,rfl,rfl⟩ := mem_filter.mp h
      refine ⟨a,?_,rfl⟩
      simp only [mem_filter,mem_univ,true_and]
      exact hg
  rw [t,Fintype.sum_prod_type,L.amount,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool,two_mul]
  simp only [P,mem_product,Bool.not_true,Bool.not_false]
  rw [@and_comm (L.label w (a,false) ∈ G) _]
  rfl

def cost (j : Kind) (i : I) (x : Fin n) : ℝ :=
  if x ∈ D.H i then 1 else ((mult j:ℝ)+(D.H i).card)/(D.free i).card

omit [DecidableEq I] in
theorem budget (j : Kind) (pos : ∀ i, 0 < (D.free i).card) :
    (∑ i, ∑ x ∈ D.B i, cost (D := D) j i x) ≤ 2*Fintype.card I + 2*∑ i, ((D.H i).card:ℝ) := by
  have h (i) : (∑ x ∈ D.B i, cost (D := D) j i x) = mult j + 2*((D.H i).card:ℝ) := by
    rw [←sum_sdiff (D.sub i)]
    have p : ((D.free i).card:ℝ) ≠ 0 := by exact_mod_cast (pos i).ne'
    have v : ∀ x ∈ D.B i \ D.H i, cost (D := D) j i x =
        ((mult j:ℝ)+(D.H i).card)/(D.free i).card := fun x hx => if_neg (mem_sdiff.mp hx).2
    rw [sum_congr rfl v]
    have u : ∀ x ∈ D.H i, cost (D := D) j i x = 1 := fun x hx => if_pos hx
    rw [sum_congr rfl u,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    change ((D.free i).card:ℝ) * _ + _ = _
    rw [mul_div_cancel₀ _ p]
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,←mul_sum,mul_comm _ (mult j:ℝ)]
  have t : (mult j:ℝ) ≤ 2 := by unfold mult;split <;> norm_num
  exact add_le_add (mul_le_mul_of_nonneg_right t (by positivity)) le_rfl

omit [DecidableEq I] in
theorem marginalError (j : Kind) (hn : 0 < n) (i) (x : Fin n) (hx : x ∈ D.B i) :
    |mass (D.law i) (fun z => x ∈ L.chunk (some j) i z) - (mult j*k j:ℕ)/(n:ℝ)| ≤
      cost (D := D) j i x := by
  have hi : (mult j*k j:ℕ) ≤ n := by
    rw [←L.card (fun _ => Equiv.refl _)]
    exact (card_le_univ _).trans (by simp)
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  by_cases hx' : x ∈ D.H i
  · have no (w : D.X i) : x ∉ L.chunk (some j) i w := by
      simp only [chunk,reduceCtorEq,if_false,union_empty,mem_image]
      rintro ⟨a,_,rfl⟩
      exact (mem_sdiff.mp (w.symm a).property).2 hx'
    simp only [mass,no,hit,if_false,mul_zero,sum_const_zero,zero_sub,abs_neg,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (mult j*k j:ℕ)/(n:ℝ)),cost,hx',if_true]
    exact (div_le_one hnr).mpr (by exact_mod_cast hi)
  let y : D.V i := ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩
  have e : mass (D.law i) (fun z => x ∈ L.chunk (some j) i z) =
      (L.pocket (some j) i).card/(Fintype.card (D.V i):ℝ) := by
    have h := firstMass y (L.pocket (some j) i)
    simp_rw [←L.localMem] at h
    exact h
  have hr := L.near j i
  have ht := Nat.mul_le_mul_left (mult j) hr.1
  have hb := Nat.mul_le_mul_left (mult j) hr.2
  simp only [Nat.mul_add,←Nat.mul_assoc] at ht hb
  have hw : ((D.free i).card:ℝ)+(D.H i).card = (D.B i).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (D.sub i)
  rw [e,L.seats,slots,(L.places i j).2,show Fintype.card (D.V i) = _ from Fintype.card_coe (D.free i),
    cost,if_neg hx']
  apply proportion _ _ _ _ _ _ hnr
    (by exact_mod_cast card_pos.mpr ⟨x,y.property⟩)
    (by positivity) (by exact_mod_cast hi) (by positivity)
  rw [hw,abs_le]
  have z : ((mult j*L.q j i:ℕ):ℝ)*n ≤ ((mult j*k j:ℕ):ℝ)*(D.B i).card + (mult j:ℝ)*n :=
    by exact_mod_cast ht
  have z' : ((mult j*k j:ℕ):ℝ)*(D.B i).card ≤ ((mult j*L.q j i:ℕ):ℝ)*n + (mult j:ℝ)*n :=
    by exact_mod_cast hb
  constructor <;> linarith

omit [DecidableEq I] in
theorem calibrated (j : Kind) (hn : 0 < n) (pos : ∀ i, 0 < (D.free i).card)
    (G : Fin n → Finset (Fin n)) (w : D.Draw) (p ξ ε ξ' : ℝ)
    (hξ : 0 ≤ ξ) (reg : Regular G univ p ξ)
    (margin : ε*n + (2*Fintype.card I + 2*∑ i, ((D.H i).card:ℝ)) + ξ ≤ ξ')
    (good : ∀ M : Finset (Fin n), ((∃ x, M = G x) ∨ (∃ x y, x ≠ y ∧ M = G x ∩ G y)) →
      |CentFBlocks.diff (CentFRegular.occ (L.chunk (some j)) M)
        (CentFRegular.expected D.law (L.chunk (some j)) M) w| ≤ ε*n) :
    Regular G (L.paint w (some j)) p ξ' := by
  have a : (0:ℝ) < n := by exact_mod_cast hn
  have t := CentFRegular.regular D.law (L.chunk (some j)) D.B (L.sub _)
    D.dis D.allB ((mult j*k j:ℕ)/(n:ℝ)) (by positivity)
    (cost (D := D) j) (L.marginalError j hn) G w p ξ (ε*n)
    (by rw [div_mul_cancel₀ _ a.ne'];exact congrArg Nat.cast (L.card w j)) reg good
  have le : (mult j*k j:ℕ)/(n:ℝ) ≤ 1 := by
    apply (div_le_one a).mpr
    rw [←L.card w]
    exact_mod_cast (card_le_univ _).trans (by simp : Fintype.card (Fin n) ≤ n)
  have h := (add_le_add (add_le_add le_rfl (budget j pos))
    (mul_le_of_le_one_left hξ le)).trans margin
  exact ⟨fun x => (t.1 x).trans h,fun x y ne => (t.2 x y ne).trans h⟩
abbrev Test (n : ℕ) := (Option Kind × Fin n × Fin n) ⊕ Fin n

def sample (G : Fin n → Finset (Fin n)) (t : Test n) : ∀ i, D.X i → ℝ :=
  match t with
  | .inl (j,x,y) => CentFRegular.occ (L.chunk j) (G x ∩ G y)
  | .inr z => L.seen (G z)

def expected (G : Fin n → Finset (Fin n)) (t : Test n) (i : I) :=
  ∑ w, D.law i w * L.sample G t i w

def good (G : Fin n → Finset (Fin n)) (ε : ℝ) (w : D.Draw) :=
  ∀ t ∈ (univ : Finset (Test n)),
    |CentFBlocks.diff (L.sample G t) (L.expected G t) w| < ε*n

theorem tests : (univ : Finset (Test n)).card = 6*(n*n)+n := by
  simp [Test,Kind]

omit [DecidableEq I] in
theorem limit (G : Fin n → Finset (Fin n)) (t : Test n) (i : I) (w : D.X i) :
    0 ≤ L.sample G t i w ∧ L.sample G t i w ≤ (D.B i).card := by
  rcases t with ⟨j,x,y⟩|z
  · simp only [sample,CentFRegular.occ]
    exact ⟨by positivity,by exact_mod_cast card_le_card (inter_subset_left.trans (L.sub j i w))⟩
  · have h := card_le_card (((L.places i 3).1).trans (show D.free i ⊆ D.B i from sdiff_subset))
    rw [(L.places i 3).2,show mult 3 = 2 by decide] at h
    simp only [sample,seen,visible]
    refine ⟨by positivity,?_⟩
    apply Nat.cast_le.mpr
    apply (card_filter_le _ _).trans
    rw [card_univ,Fintype.card_fin]
    omega

omit [DecidableEq I] in
theorem funds (G : Fin n → Finset (Fin n)) (t : Test n) :
    ∑ i, L.expected G t i ≤ n := by
  have h (i) : L.expected G t i ≤ (D.B i).card := by
    calc
      _ ≤ ∑ w, D.law i w * (D.B i).card := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (L.limit G t i w).2 (by unfold law uniform; positivity)
      _ = _ := by rw [←sum_mul,D.norm,one_mul]
  exact (sum_le_sum fun i _ => h i).trans (by rw [←Nat.cast_sum,D.width])

omit [DecidableEq I] in
theorem regular (j : Kind) (hn : 0 < n) (pos : ∀ i, 0 < (D.free i).card)
    (G : Fin n → Finset (Fin n)) (w : D.Draw) (p ξ ε ξ' : ℝ)
    (hξ : 0 ≤ ξ) (reg : Regular G univ p ξ)
    (margin : ε*n + (2*Fintype.card I + 2*∑ i, ((D.H i).card:ℝ)) + ξ ≤ ξ')
    (valid : L.good G ε w) :
    Regular G (L.paint w (some j)) p ξ' := by
  apply L.calibrated j hn pos G w p ξ ε ξ' hξ reg margin
  intro M h
  rcases h with ⟨x,rfl⟩|⟨x,y,_,rfl⟩
  · rw [←inter_self (G x)]
    exact (valid (.inl (some j,x,x)) (mem_univ _)).le
  exact (valid (.inl (some j,x,y)) (mem_univ _)).le
omit [DecidableEq I] in
theorem visBound (G : Finset (Fin n)) (p ε δ : ℝ) (hp : |p| ≤ 1)
    (localG : ∀ i, |(G.subtype (· ∈ D.free i)).card/(Fintype.card (D.V i):ℝ)-p| ≤ ε)
    (size : ∀ i, 1/(Fintype.card (D.V i)-1:ℝ) ≤ δ) :
    |(∑ i, ∑ w, D.law i w * L.seen G i w) - k 3*p^2| ≤ k 3*(δ+2*ε) := by
  rw [←L.total 3,Nat.cast_sum,sum_mul,sum_mul,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun i _ => visApprox (L.seat i) _ p ε δ hp (localG i) (size i)

theorem visGood (G : Fin n → Finset (Fin n)) (w : D.Draw) (p ε δ η : ℝ)
    (hp : |p| ≤ 1) (z : Fin n)
    (localG : ∀ i, |((G z).subtype (· ∈ D.free i)).card/(Fintype.card (D.V i):ℝ)-p| ≤ ε)
    (size : ∀ i, 1/(Fintype.card (D.V i)-1:ℝ) ≤ δ) (valid : L.good G η w) :
    |(∑ xy ∈ G z ×ˢ G z, hit (L.ask w xy.1 xy.2))/2 - k 3*p^2| ≤ η*n + k 3*(δ+2*ε) := by
  rw [L.incidence,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have h := (valid (.inr z) (mem_univ _)).le
  rw [CentFBlocks.diff,sum_sub_distrib] at h
  exact (abs_sub_le _ _ _).trans (add_le_add h (L.visBound (G z) p ε δ hp localG size))
end Layout
end Board
end CentG
end

end

section
/- Quota blocks in a single draw. Rafael Jerônimo de Lima e Silva with Codex. -/
open Finset CentC CentD CentFBlocks
open FP53 (value tick)
open scoped Classical
noncomputable section
namespace M7
variable {I J : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]

omit [Fintype I] [DecidableEq I] in
theorem dominate (A : Finset I) (x : I → ℝ) (h v r : ℝ) (hh : 0 < h)
    (ok : ∀ i, |x i| ≤ v) (small : 2*v ≤ 1) :
    value h (r + ∑ i ∈ A, (x i - 2*v^2-h)) ≤ value h r * ∏ i ∈ A, (1+x i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    obtain ⟨a,b⟩ := abs_le.mp (ok i)
    have c : (x i)^2 ≤ v^2 := by nlinarith
    rw [sum_insert hi,prod_insert hi]
    have t := tick (r := r + ∑ j ∈ A, (x j - 2*v^2-h))
      (t := r + (x i - 2*v^2-h + ∑ j ∈ A, (x j - 2*v^2-h)))
      (x := x i) hh (by linarith) (by linarith)
    rw [mul_comm (1+x i),←mul_assoc]
    exact t.trans (mul_le_mul_of_nonneg_right ih (by linarith))

def risk (m : ℕ) (D s h U : ℝ) := value h (m*(2*(s*D)^2+h)-s*U)

theorem upper (p f : ∀ i, X i → ℝ) (μ : I → ℝ) (D s h U : ℝ)
    (nn : ∀ i x, 0 ≤ p i x) (one : ∀ i, ∑ x, p i x = 1)
    (dev : ∀ i x, |f i x-μ i| ≤ D) (avg : ∀ i, ∑ x, p i x * f i x = μ i)
    (hh : 0 < h) (small : 2*|s| *D ≤ 1) :
    mass (law p) (fun w => |s| *U ≤ s*diff f μ w) ≤ risk (Fintype.card I) D |s| h U := by
  let g (i : I) (x : X i) := 1+s*(f i x-μ i)
  have ex (i : I) : ∑ x, p i x * g i x = 1 := by
    have e (x : X i) : p i x * g i x = p i x + s * (p i x*f i x - p i x*μ i) := by
      unfold g
      ring
    simp_rw [e,sum_add_distrib,←mul_sum,sum_sub_distrib,←sum_mul,one,avg]
    ring
  let R := risk (Fintype.card I) D |s| h U
  have pos : 0 < R := zpow_pos (by linarith : 0 < 1+h) _
  have eq : (∑ w, law p w * (R * ∏ i, g i (w i))) = R := by
    simp_rw [mul_left_comm (law p _) R, ←mul_sum,law,←prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => p i x*g i x)]
    simp [ex]
  apply le_trans _ eq.le
  apply sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ law p w from prod_nonneg fun i _ => nn i _)
  let x (i : I) := s*(f i (w i)-μ i)
  have ok (i : I) : |x i| ≤ |s| *D := by
    unfold x; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (dev i _) (abs_nonneg _)
  have sc : 2*(|s| *D) ≤ 1 := by linarith
  unfold hit
  split
  · rename_i yes
    apply le_trans _ (dominate univ x h (|s| *D)
      (Fintype.card I*(2*(|s| *D)^2+h)-|s| *U) hh ok sc)
    apply CentE.Setup.gridOne hh.le
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
    have e : ∑ i, x i = s*diff f μ w := by unfold diff x; rw [mul_sum]
    rw [e]
    linarith
  · apply mul_nonneg pos.le
    exact prod_nonneg fun i _ => show 0 ≤ 1+x i by linarith [(abs_le.mp (ok i)).1]

theorem twoSided (p f : ∀ i, X i → ℝ) (μ : I → ℝ) (D s h U : ℝ)
    (nn : ∀ i x, 0 ≤ p i x) (one : ∀ i, ∑ x, p i x = 1)
    (lim : ∀ i x, 0 ≤ f i x ∧ f i x ≤ D) (avg : ∀ i, ∑ x, p i x * f i x = μ i)
    (hh : 0 < h) (hs : 0 < s) (small : 2*s*D ≤ 1) :
    mass (law p) (fun w => U ≤ |diff f μ w|) ≤ 2*risk (Fintype.card I) D s h U := by
  have dev (i) (x) : |f i x - μ i| ≤ D := by
    have a : 0 ≤ μ i := (avg i) ▸ sum_nonneg (fun y _ => mul_nonneg (nn i y) (lim i y).1)
    have b : μ i ≤ D := by
      rw [←avg i]
      apply le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (lim i y).2 (nn i y))
      rw [←sum_mul,one,one_mul]
    exact abs_le.mpr ⟨by linarith [(lim i x).1],by linarith [(lim i x).2]⟩
  have a := upper p f μ D s h U nn one dev avg hh (by rwa [abs_of_pos hs])
  have b := upper p f μ D (-s) h U nn one dev avg hh (by rwa [abs_neg,abs_of_pos hs])
  simp only [abs_neg,abs_of_pos hs] at a b
  rw [two_mul]
  apply le_trans _ (add_le_add a b)
  unfold mass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ law p w from prod_nonneg fun i _ => nn i _)
  unfold hit
  split
  · rename_i bad
    rcases le_total 0 (diff f μ w) with l|l
    · rw [abs_of_nonneg l] at bad
      rw [if_pos (mul_le_mul_of_nonneg_left bad hs.le)]
      split <;> norm_num
    rw [abs_of_nonpos l] at bad
    rw [if_pos (show s * U ≤ -s * diff f μ w by rw [neg_mul,←mul_neg]; exact mul_le_mul_of_nonneg_left bad hs.le)]
    split <;> norm_num
  · split <;> split <;> norm_num
theorem accept (T : Finset J) (p : ∀ i, X i → ℝ) (f : J → ∀ i, X i → ℝ)
    (μ : J → I → ℝ) (D η n δ s h : ℝ)
    (nn : ∀ i x, 0 ≤ p i x) (one : ∀ i, ∑ x, p i x = 1)
    (lim : ∀ j ∈ T, ∀ i x, 0 ≤ f j i x ∧ f j i x ≤ D)
    (avg : ∀ j ∈ T, ∀ i, ∑ x, p i x * f j i x = μ j i)
    (hs : 0 < s) (hh : 0 < h) (small : 2*s*D ≤ 1)
    
    (risk : T.card * (2*M7.risk (Fintype.card I) D s h (η*n)) ≤ δ) (low : δ < 1) :
    let good := fun ω => ∀ j ∈ T, |diff (f j) (μ j) ω| < η*n
    let P := law p
    let R := retain P good
    1-δ ≤ mass P good ∧ (∀ w, 0 ≤ R w) ∧ (∑ w, R w = 1) ∧
      (∀ w, 0 < R w → 0 < P w ∧ good w) ∧
      (∀ g : (∀ i, X i) → ℝ, (∀ w, 0 ≤ g w) → (∀ w, g w ≤ 1) →
        |(∑ w, R w * g w) - ∑ w, P w * g w| ≤ δ) ∧
      ∀ A B : (∀ i, X i) → Prop, ∀ t r : ℝ, 0 ≤ t →
        mass P B ≤ (t-r) * mass P A → (1+t)*δ ≤ r * mass P A →
        mass R B ≤ t * mass R A := by
  intro good P R
  have pp (w) : 0 ≤ P w := prod_nonneg fun i _ => nn i _
  have per (j) (hj : j ∈ T) := twoSided p (f j) (μ j) D s h (η*n) nn one
    (lim j hj) (avg j hj) hh hs small
  have b := sum_le_sum per
  rw [sum_const,nsmul_eq_mul] at b
  have pn : ∑ w, P w = 1 := norm p one
  have ok : 1-δ ≤ mass P good := by
    rw [sub_le_comm,←pn]
    apply le_trans _ (b.trans risk)
    unfold mass
    rw [←sum_sub_distrib,sum_comm]
    apply sum_le_sum
    intro w _
    by_cases g : good w
    · rw [show hit (good w) = 1 by simp [hit,g],mul_one,sub_self]
      exact sum_nonneg fun j _ => mul_nonneg (pp w) (by unfold hit;split <;> norm_num)
    unfold good at g
    push Not at g
    obtain ⟨j,hj,bad⟩ := g
    apply le_trans _ (single_le_sum (f := fun z => P w *
      hit (η*n ≤ |diff (f z) (μ z) w|)) (fun _ _ =>
        mul_nonneg (pp w) (by unfold hit;split <;> norm_num)) hj)
    simp only [hit,if_pos bad,mul_one]
    exact sub_le_self _ (mul_nonneg (pp w) (by split <;> norm_num))
  obtain ⟨a,c,h,k⟩ := reject P pp pn good (by linarith)
  have test : ∀ g : (∀ i, X i) → ℝ, (∀ w, 0 ≤ g w) → (∀ w, g w ≤ 1) →
      |(∑ w, R w * g w) - ∑ w, P w * g w| ≤ δ :=
    fun g l u => (k g l u).trans (by linarith)
  refine ⟨ok,a,c,h,test,?_⟩
  intro A B t r ht hB loss
  have cmp (U : (∀ i, X i) → Prop) : |mass R U - mass P U| ≤ δ :=
    test (fun w => hit (U w)) (by intros; unfold hit; split <;> norm_num)
      (by intros; unfold hit; split <;> norm_num)
  linarith [(abs_le.mp (cmp B)).2,mul_le_mul_of_nonneg_left (abs_le.mp (cmp A)).1 ht]

end M7
end

end

section
open Finset CentC CentD CentE CentG CentG.Board CentG.Board.Layout
open scoped Classical
noncomputable section
namespace M7
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {D : Board I n}
  {k : Kind → ℕ} (L : D.Layout k)

structure Stage (D : Board I n) where
  G : Fin n → Finset (Fin n)
  sym : ∀ x y, x ∈ G y ↔ y ∈ G x
  p : ℝ
  hp : 0 ≤ p
  hu : p ≤ 1
  hn : 0 < n
  pos : ∀ i, 0 < (D.free i).card
  ξ : ℝ
  init : 0 ≤ ξ
  reg : Regular G univ p ξ
  u : ℝ
  wide : ∀ i, ((D.B i).card:ℝ) ≤ u
  η : ℝ
  s : ℝ
  h : ℝ
  hs : 0 < s
  hh : 0 < h
  tiny : 2*s*u ≤ 1
  δ : ℝ
  tail : ((6*(n*n)+n:ℕ):ℝ)*(2*risk (Fintype.card I) u s h (η*n)) ≤ δ
  lt : δ < 1

variable (a : Stage D)
def raw (D : Board I n) := CentFBlocks.law D.law
def Q := retain (raw D) (L.good a.G a.η)

theorem draw :
    (∀ w, 0 ≤ Q L a w) ∧ (∑ w, Q L a w = 1) ∧
    (∀ w, 0 < Q L a w → L.good a.G a.η w) ∧
    (∀ A : D.Draw → Prop, |mass (Q L a) A - mass (raw D) A| ≤ a.δ) ∧
    ∀ U V : D.Draw → Prop, ∀ t z : ℝ, 0 ≤ t →
      mass (raw D) V ≤ (t-z)*mass (raw D) U → (1+t)*a.δ ≤ z*mass (raw D) U →
      mass (Q L a) V ≤ t*mass (Q L a) U := by
  obtain ⟨_,nn,one,supp,test,transfer⟩ := accept univ D.law (L.sample a.G) (L.expected a.G)
    a.u a.η n a.δ a.s a.h (fun _ _ => by unfold Board.law CentFInclusion.uniform; positivity)
    D.norm (fun t _ i w => ⟨(L.limit a.G t i w).1,(L.limit a.G t i w).2.trans (a.wide i)⟩)
    (fun _ _ _ => rfl) a.hs a.hh a.tiny (by rw [tests];exact a.tail) a.lt
  exact ⟨nn,one,fun w h => (supp w h).2,fun A => test (fun w => hit (A w))
    (by intro w; unfold hit; split <;> norm_num) (by intro w; unfold hit; split <;> norm_num),transfer⟩

theorem existsGood : ∃ w, L.good a.G a.η w := by
  by_contra! bad
  obtain ⟨nn,one,supp,_⟩ := draw L a
  have zero : ∑ w, Q L a w = 0 := sum_eq_zero fun w _ =>
    le_antisymm (le_of_not_gt fun h => bad w (supp w h)) (nn w)
  exact one_ne_zero (one.symm.trans zero)

def pick (w : D.Draw) : D.Draw :=
  if L.good a.G a.η w then w else (existsGood L a).choose

theorem picked (w : D.Draw) : L.good a.G a.η (pick L a w) := by
  unfold pick
  split
  · assumption
  exact (existsGood L a).choose_spec

theorem pull (A : D.Draw → Prop) :
    mass (Q L a) (fun w => A (pick L a w)) = mass (Q L a) A := by
  apply sum_congr rfl
  intro w _
  rcases ((draw L a).1 w).eq_or_lt with e|e
  · simp [←e]
  have hw : pick L a w = w := if_pos ((draw L a).2.2.1 w e)
  exact congrArg (fun z => Q L a w * hit (A z)) hw

theorem compare (A : D.Draw → Prop) :
    |mass (Q L a) (fun w => A (pick L a w)) - mass (raw D) A| ≤ a.δ := by
  rw [pull]
  exact (draw L a).2.2.2.1 A

def error (a : Stage D) := a.η*n+(2*Fintype.card I+2*∑ i, ((D.H i).card:ℝ))+a.ξ

theorem colour (w : D.Draw) (j : Kind) :
    Regular a.G (L.paint (pick L a w) (some j)) a.p (error a) :=
  L.regular j a.hn a.pos a.G _ a.p a.ξ a.η (error a) a.init a.reg le_rfl (picked L a w)

theorem birth (w : D.Draw) (z : Fin n) (ε e : ℝ)
    (loc : ∀ i, |((a.G z).subtype (· ∈ D.free i)).card/(Fintype.card (D.V i):ℝ)-a.p| ≤ ε)
    (sz : ∀ i, 1/(Fintype.card (D.V i)-1:ℝ) ≤ e) :
    |(∑ xy ∈ a.G z ×ˢ a.G z, hit (L.ask (pick L a w) xy.1 xy.2))/2 - k 3*a.p^2| ≤
      a.η*n + k 3*(e+2*ε) :=
  L.visGood a.G _ a.p ε e a.η (by rw [abs_of_nonneg a.hp]; exact a.hu) z loc sz (picked L a w)
end M7
end

end
section
open Finset CentC CentD CentE CentG CentG.Board CentG.Board.Layout CentFInclusion
open scoped Classical
noncomputable section
namespace M7

theorem quarter (a b c v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ca : c ≤ a) (cb : c ≤ b) (u : a+b ≤ v+c) (hv : 1 < v) :
    |(a*b-c)/(v*(v-1)) - a/v*(b/v)| ≤ 1/(4*(v-1)) := by
  have av : a ≤ v := by linarith
  have bv : b ≤ v := by linarith
  have lo : -(v^2) ≤ 4*(a*b-v*c) := by
    nlinarith only [mul_le_mul ca cb hc ha,sq_nonneg (v-2*c)]
  have hi : 4*(a*b-v*c) ≤ v^2 := by
    rcases le_total (a+b) v with e|e
    · nlinarith only [sq_nonneg (a-b),mul_nonneg (show 0 ≤ v by linarith) hc,
        mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ v+(a+b) by linarith)]
    have t : v*c ≥ v*(a+b-v) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith only [t,sq_nonneg (a-b),mul_nonneg (sub_nonneg.mpr e)
      (show 0 ≤ v+(v-a)+(v-b) by linarith)]
  have vp : 0 < v := by linarith
  have vm : 0 < v-1 := by linarith
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem overlap {V : Type} [Fintype V] [DecidableEq V] (x y : V) (ne : x ≠ y)
    (A B : Finset V) :
    |mass (uniform (Equiv.Perm V)) (fun q => q x ∈ A ∧ q y ∈ B) -
      A.card/(Fintype.card V:ℝ)*(B.card/(Fintype.card V:ℝ))| ≤
      1/(4*(Fintype.card V-1:ℝ)) := by
  have h := card_le_univ ({x,y} : Finset V)
  simp [ne] at h
  rw [twoMass x y ne]
  apply quarter _ _ _ _ (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast card_le_card (inter_subset_left (s₁ := A) (s₂ := B)))
    (by exact_mod_cast card_le_card (inter_subset_right (s₁ := A) (s₂ := B)))
  · exact_mod_cast (show A.card+B.card ≤ Fintype.card V + (A ∩ B).card by
      have := card_union_add_card_inter A B
      have := card_le_univ (A ∪ B)
      omega)
  exact_mod_cast (show 1 < Fintype.card V by omega)

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {D : Board I n}
  {k : Kind → ℕ} (L : D.Layout k) (a : Stage D)
def share (n : ℕ) (k : Kind → ℕ) (j : Kind) := (mult j*k j:ℕ)/(n:ℝ)
def both (x y : Fin n) (j l : Kind) (w : D.Draw) :=
  x ∈ L.paint w (some j) ∧ y ∈ L.paint w (some l)
def fee (i b : I) (x y : Fin n) (j l : Kind) :=
  a.δ + ((if i = b then 1/(4*(Fintype.card (D.V i)-1:ℝ)) else 0) +
    (cost (D := D) j i x + cost (D := D) l b y))

theorem pairs (i b : I) (x : D.V i) (y : D.V b) (ne : x.val ≠ y.val) (j l : Kind) :
    |mass (Q L a) (fun w => both L x.val y.val j l (pick L a w)) -
      share n k j * share n k l| ≤ fee a i b x.val y.val j l := by
  let P (i : I) (x : D.V i) (j : Kind) := mass (D.law i) (fun z => x.val ∈ L.chunk (some j) i z)
  have unitP (i) (x : D.V i) (j) : |P i x j| ≤ 1 := by
    have h := firstMass x (L.pocket (some j) i)
    simp_rw [←L.localMem] at h
    change |mass (D.law i) (fun z => x.val ∈ L.chunk (some j) i z)| ≤ 1
    apply le_trans (le_of_eq (congrArg abs h))
    rw [abs_of_nonneg (by positivity)]
    have v := a.pos i
    exact (div_le_one (by rw [Fintype.card_coe];exact_mod_cast v)).mpr
      (by exact_mod_cast card_le_univ _)
  have sj : |share n k j| ≤ 1 := by
    unfold share
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_one (by exact_mod_cast a.hn)).mpr
    rw [←L.card (fun _ => Equiv.refl _)]
    exact_mod_cast (card_le_univ _).trans (by simp)
  apply (abs_sub_le _ _ _).trans (add_le_add (compare L a (both L x.val y.val j l)) ?_)
  apply (abs_sub_le _ (P i x j * P b y l) _).trans
  apply add_le_add
  · unfold both raw P
    simp_rw [L.mem _ _ i x.val (mem_sdiff.mp x.property).1,
      L.mem _ _ b y.val (mem_sdiff.mp y.property).1]
    by_cases e : i = b
    · subst b
      rw [if_pos rfl]
      have h := overlap x y (fun e => ne (congrArg Subtype.val e))
        (L.pocket (some j) i) (L.pocket (some l) i)
      rw [←firstMass x,←firstMass y] at h
      simp_rw [←L.localMem] at h
      exact (abs_sub_le _ _ _).trans (add_le_add
        (le_of_eq (congrArg abs (sub_eq_zero.mpr
          (single D.law D.norm i (fun z => x.val ∈ L.chunk (some j) i z ∧
            y.val ∈ L.chunk (some l) i z))))) h |>.trans (by simp))
    rw [if_neg e]
    exact le_of_eq ((congrArg abs (sub_eq_zero.mpr (separate D.law D.norm i b e
      (fun z => x.val ∈ L.chunk (some j) i z) (fun z => y.val ∈ L.chunk (some l) b z)))).trans abs_zero)
  apply (abs_sub_le _ (share n k j * P b y l) _).trans
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (unitP b y l)).trans
    (L.marginalError j a.hn i x.val (mem_sdiff.mp x.property).1))
    ((mul_le_of_le_one_left (abs_nonneg _) sj).trans
      (L.marginalError l a.hn b y.val (mem_sdiff.mp y.property).1))
end M7
end

end
end QuotaBlocks743
