import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Erdős 743 RC22, Rafael Jerônimo de Lima e Silva and OpenAI Codex.
Collision counting and local selection for the step by @kumagi. -/
namespace RootSlots
open Finset
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

omit [DecidableEq V] in
theorem heavy (s : Finset V) (f : V → ℕ) (N d : ℕ)
    (mass : ∑ v ∈ s, f v ≤ N*d) (big : ∀ v ∈ s, N ≤ 4*f v) (pos : 0 < N) :
    s.card ≤ 4*d := by
  have a := sum_le_sum big
  rw [sum_const, ← Finset.mul_sum] at a
  change s.card * N ≤ 4 * ∑ v ∈ s, f v at a
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc, Nat.mul_comm d N]
  exact a.trans (Nat.mul_le_mul_left 4 mass)

omit [DecidableEq V] in
theorem block (s : Finset V) (bad : V → Finset I) (d : ℕ)
    (h : ∀ v ∈ s, (bad v).card ≤ d) :
    (s.biUnion bad).card ≤ s.card*d := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum h

theorem chooseFree (a b : Finset I) (h : b.card < a.card) :
    ∃ i ∈ a, i ∉ b := by
  by_contra! hn
  exact (Nat.not_lt_of_le (card_le_card (show a ⊆ b from fun _ hi => hn _ hi))) h

theorem allowance (N d h r b i f u bad : ℕ) (hi : i < b)
    (hf : f ≤ r+4*i) (hu : u ≤ 2*i)
    (room : 4*(1+h+4*d+4*b+(r+4*b)+(2*(r+4*b)+4*b+d+h)*d) ≤ 3*N)
    (light : 4*bad < N) :
    1+h+bad+4*d+2*u+f+(2*f+2*u+d+h)*d < N := by
  have := Nat.mul_le_mul_right d
    (show 2*f+2*u+d+h ≤ 2*(r+4*b)+4*b+d+h by omega)
  omega

end RootSlots
