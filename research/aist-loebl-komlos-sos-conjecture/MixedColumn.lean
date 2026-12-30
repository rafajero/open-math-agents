/- Erdős 580, OH18. Rafael Jerônimo de Lima e Silva with Codex.
Mixed column criterion and quantitative estimates, with the counting
argument of rev18. These lemmas do not assert a tree embedding. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace E580.OH18
open Finset

/-- A column with a root in the prescribed pool and b additional rows.
A and B count neighbours in two disjoint pools. At most t positions
per external row are missed on average. -/
theorem mixedColumn {V : Type*} (s : Finset V) (A B : V → ℕ) (b u t : ℕ)
    (cap : ∀ z ∈ s, B z ≤ u) (large : b ≤ u)
    (hits : t * b < ∑ z ∈ s, A z)
    (miss : (∑ z ∈ s, (u - B z)) ≤ t * u) :
    ∃ z ∈ s, 0 < A z ∧ b < A z + B z := by
  by_contra! h
  have pos : 0 < u ∨ b = 0 := by omega
  rcases pos with pos | zero
  · apply (Nat.not_le_of_gt hits)
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = ∑ z ∈ s, A z * u := sum_mul ..
      _ ≤ ∑ z ∈ s, (u - B z) * b := by
        refine sum_le_sum fun z hz => ?_
        have cap' := cap z hz
        by_cases e : A z = 0
        · simp [e]
        have eq := Nat.sub_add_cancel cap'
        have one := Nat.mul_le_mul_right u (h z hz (by omega))
        have two := Nat.mul_le_mul_left (B z) large
        nlinarith [congrArg (fun x => x * b) eq]
      _ = (∑ z ∈ s, (u - B z)) * b := (sum_mul ..).symm
      _ ≤ t * u * b := Nat.mul_le_mul_right b miss
      _ = t * b * u := by rw [Nat.mul_right_comm]
  · have all : (∑ z ∈ s, A z) = 0 := by
      refine sum_eq_zero fun z hz => ?_
      have := h z hz
      omega
    omega

/-- Sufficient integer budget for all steps in decreasing order.
The fixed spare count g is separate from any later gains. -/
theorem mixedBudget (a b k L g f : ℕ)
    (width : 40 * L ≤ a) (hk : 2 ≤ k) (kl : k ≤ L)
    (g1 : 1 ≤ g) (g4 : g ≤ 4 * L) (bg : b ≤ 2 * g + 1)
    (paid : k * f ≤ a + 2 * k) :
    (k - 1) * (a + b) < (k + g) * (a - b - f) := by
  have gf : 2 * (g * f) ≤ g * a + 2 * g * k := by
    nlinarith [Nat.mul_le_mul_left g paid, Nat.mul_le_mul_right (g * f) hk]
  have upper : (2*k+g) * b + 2*k + 2*g*k ≤ 19 * L * g := by
    have v := Nat.mul_le_mul_left (2*k+g) bg
    nlinarith [Nat.mul_le_mul_right g kl, Nat.mul_le_mul_left k g1,
      Nat.mul_le_mul_left g g4, Nat.mul_le_mul_left g (show 1 ≤ L by omega)]
  have key : (k + g) * (b + f) + (k - 1) * (a + b) < (k + g) * a := by
    have e : k - 1 + 1 = k := by omega
    nlinarith [Nat.mul_le_mul_right g width, Nat.mul_pos (show 0 < L by omega) g1,
      congrArg (fun x => x * (a+b)) e]
  have w := Nat.mul_le_mul_left (k+g) (show a ≤ a-b-f+(b+f) by omega)
  nlinarith

/-- Saturated side: few mixed columns imply few missing positions. -/
theorem tightLoss (x e p b : ℕ) (external : e ≤ 2*x)
    (root : p*x ≤ p*4 + e*b) (ratio : 12*b < p) : x ≤ 4 := by
  by_contra! h
  nlinarith [Nat.mul_le_mul_right b external,
    Nat.mul_le_mul_left (x-5) (show 12*b+1 ≤ p by omega),
    congrArg (fun z => z * (12*b+1)) (show x-5+5=x by omega),
    congrArg (fun z => z * p) (show x-5+5=x by omega)]

/-- How much spare capacity can have been spent from the external pool? -/
theorem spareStep (L k g used take : ℕ) (small : k ≤ L)
    (gain : used ≤ g) (before : used ≤ 7 * L)
    (limit : take ≤ k) (gate : 6*k ≤ g → take = 0) :
    used + take ≤ 7 * L := by
  by_cases big : 6*k ≤ g
  · rw [gate big]
    omega
  omega

end E580.OH18
