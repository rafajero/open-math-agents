import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite mixing estimate for the alternative approach to Erdős 743
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. This is the
Doeblin minorisation estimate, with an explicit two-step walk criterion.
The graph can be irregular and the reference distribution need not be uniform.
-/

namespace StarMix
open Finset
variable {V : Type} [Fintype V]

/-- A lower bound for one row contracts a density around its mean. -/
theorem contract (q π f : V → ℝ) (δ R : ℝ)
    (hq : ∑ v, q v = 1) (hp : ∑ v, π v = 1)
    (hm : ∀ v, δ * π v ≤ q v)
    (hmean : ∑ v, π v * f v = 1) (hf : ∀ v, |f v - 1| ≤ R) :
    |∑ v, q v * f v - 1| ≤ (1-δ) * R := by
  let a := fun v => q v - δ * π v
  have ha (v) : 0 ≤ a v := sub_nonneg.mpr (hm v)
  have sumA : ∑ v, a v = 1 - δ := by
    simp only [a,sum_sub_distrib,← mul_sum,hq,hp,mul_one]
  have sumF : ∑ v, a v * (f v - 1) = ∑ v, q v * f v - 1 := by
    simp only [a,sub_mul,mul_sub,mul_one,mul_assoc,sum_sub_distrib,← mul_sum,hmean,hq,hp]
    ring
  rw [← sumF,← sumA,abs_le]
  constructor
  · rw [← mul_neg,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_le.mp (hf i)).1 (ha i)
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_le.mp (hf i)).2 (ha i)

/-- Every common intermediary contributes at least h², so k of them
    give a uniform lower bound. Only these k paths are needed. -/
theorem twoStep (P : V → V → ℝ) (h : ℝ) (k : ℕ)
    (h0 : 0 ≤ h) (pos : ∀ x y, 0 ≤ P x y)
    (paths : ∀ x y, ∃ S : Finset V, k ≤ S.card ∧ ∀ z ∈ S, h ≤ P x z ∧ h ≤ P z y)
    (x y : V) : k * (h*h) ≤ ∑ z, P x z * P z y := by
  obtain ⟨S,hS,hp⟩ := paths x y
  calc
    _ ≤ (S.card : ℝ) * (h*h) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (mul_nonneg h0 h0)
    _ = ∑ _z ∈ S, h*h := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ S, P x z * P z y := sum_le_sum fun z hz =>
      mul_le_mul (hp z hz).1 (hp z hz).2 h0 (pos _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => mul_nonneg (pos _ _) (pos _ _))

/-- Iterate the estimate for a stationary measure, using only functions
    of mean one. -/
theorem iterate (Q : V → V → ℝ) (π : V → ℝ) (δ R : ℝ)
    (hq : ∀ x, ∑ v, Q x v = 1) (hp : ∑ v, π v = 1)
    (hm : ∀ x v, δ * π v ≤ Q x v)
    (hs : ∀ v, ∑ x, π x * Q x v = π v)
    (f : ℕ → V → ℝ) (step : ∀ n x, f (n+1) x = ∑ v, Q x v * f n v)
    (hmean : ∑ v, π v * f 0 v = 1) (hf : ∀ v, |f 0 v - 1| ≤ R)
    (n : ℕ) : (∑ v, π v * f n v = 1) ∧ ∀ v, |f n v - 1| ≤ (1-δ)^n * R := by
  induction n with
  | zero => exact ⟨hmean,by simpa using hf⟩
  | succ n ih =>
    constructor
    · simp_rw [step,mul_sum,← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul,hs]
      exact ih.1
    intro v
    rw [step,pow_succ',mul_assoc]
    exact contract _ π _ δ _ (hq v) hp (hm v) ih.1 ih.2

end StarMix
