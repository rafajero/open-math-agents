import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

open Finset
namespace SumnerLowDegree.OrderedArms

variable {I V : Type} [DecidableEq I]

/-- Each routed position after the current tip belongs to a strictly later
arm. The corresponding suffix budget pays for all such positions. -/
theorem later_positions_paid (P : Finset V) (S : Finset I)
    (owner : V → I) (d q : I → ℕ)
    (later : ∀ v ∈ P, owner v ∈ S)
    (capacity : ∀ i ∈ S, (P.filter fun v => owner v = i).card ≤ d i)
    (suffix : ∑ i ∈ S, d i ≤ 2 * ∑ i ∈ S, q i) :
    P.card ≤ 2 * ∑ i ∈ S, q i := by
  exact (le_of_eq (card_eq_sum_card_fiberwise later)).trans
    ((sum_le_sum capacity).trans suffix)

/-- An arm with enough spare budget can pay all excess in any suffix
which contains it. -/
theorem paid_by_last (S : Finset I) (last : I) (hlast : last ∈ S)
    (d q : I → ℕ) (pays : ∑ i ∈ S.erase last, (d i - 2 * q i) + d last ≤ 2 * q last) :
    ∑ i ∈ S, d i ≤ 2 * ∑ i ∈ S, q i := by
  have pointwise : ∑ i ∈ S.erase last, d i ≤
      ∑ i ∈ S.erase last, (2 * q i + (d i - 2 * q i)) :=
    sum_le_sum (fun i _ => by omega)
  rw [sum_add_distrib, ← mul_sum] at pointwise
  have hd := sum_erase_add S d hlast
  have hq := sum_erase_add S q hlast
  omega

/-- Numerical budgets for the five length-ordered arms of the 192-vertex
profile. Index k ranges from the whole list down to its empty suffix. -/
theorem profile192 (k : Fin 6) :
    (([7, 7, 15, 15, 15] : List ℕ).drop k.val).sum ≤
      2 * (([2, 2, 30, 30, 30] : List ℕ).drop k.val).sum := by
  fin_cases k <;> decide

#print axioms later_positions_paid
#print axioms paid_by_last
#print axioms profile192
end SumnerLowDegree.OrderedArms
