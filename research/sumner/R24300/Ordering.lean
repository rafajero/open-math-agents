import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace SumnerLowDegree.Ordering
variable {I : Type} [Fintype I] [DecidableEq I]

/-- For a nonpositive total, any initial segment taking nonpositive
balances first still has nonpositive total. -/
theorem pay_segment (f g : I → ℕ) (S : Finset I)
    (total : ∑ i, f i ≤ ∑ i, g i)
    (ordered : ∀ i ∈ S, ∀ j ∉ S, g i < f i → g j ≤ f j) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ S, g i := by
  by_cases ok : ∀ i ∈ S, f i ≤ g i
  · exact sum_le_sum ok
  push Not at ok
  obtain ⟨i,m,bad⟩ := ok
  have rev : ∑ j ∈ Sᶜ, g j ≤ ∑ j ∈ Sᶜ, f j :=
    sum_le_sum (fun j h => ordered i m j (mem_compl.mp h) bad)
  have hf := sum_add_sum_compl S f
  have hg := sum_add_sum_compl S g
  omega

theorem ordered_sources (p q : I → ℕ) (S : Finset I)
    (total : ∑ i, q i ≤ 2 * ∑ i, p i)
    (first : ∀ i ∈ S, ∀ j ∉ S, 2*p i < q i → 2*p j ≤ q j) :
    ∑ i ∈ S, q i ≤ 2 * ∑ i ∈ S, p i := by
  rw [mul_sum] at total ⊢
  exact pay_segment q (fun i => 2*p i) S total first

theorem ordered_sinks (q : I → ℕ) (d : ℕ) (S : Finset I)
    (total : Fintype.card I * d ≤ 2 * ∑ i, q i)
    (last : ∀ i ∈ S, ∀ j ∉ S, 2*q i < d → 2*q j ≤ d) :
    S.card * d ≤ 2 * ∑ i ∈ S, q i := by
  rw [mul_sum] at total ⊢
  have h : ∑ _i : I, d ≤ ∑ i, 2*q i := by simpa using total
  simpa using pay_segment (fun _ => d) (fun i => 2*q i) S h last

omit [DecidableEq I] in
theorem alternatives (p q : I → ℕ) (d : ℕ) :
    (∑ i, q i) ≤ 2 * ∑ i, p i ∨
    Fintype.card I * d ≤ 2 * ∑ i, q i ∨
    2 * ∑ i, (p i - 1) ≤ Fintype.card I * d := by
  have h : ∑ i, (p i - 1) ≤ ∑ i, p i := sum_le_sum (fun i _ => Nat.sub_le _ _)
  omega

#print axioms pay_segment
#print axioms ordered_sources
#print axioms ordered_sinks
#print axioms alternatives
end SumnerLowDegree.Ordering
