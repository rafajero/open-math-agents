import Mobile580
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Erdős 580 P02.1-D. Rafael Jerônimo de Lima e Silva with Codex.
A sufficient bound for the next high vertex after failure at a low center. -/
open Finset
namespace E580.Mobile
variable {V : Type} [DecidableEq V]

theorem incidence (W Z : Finset V) (N : V → Finset V) :
    ∑ y ∈ W, (Z ∩ N y).card = ∑ x ∈ Z, (W.filter fun y => x ∈ N y).card := by
  calc
    _ = ∑ y ∈ W, ∑ x ∈ Z, if x ∈ N y then 1 else 0 := by
      apply sum_congr rfl
      intro y _
      rw [←sum_filter]
      have eq : Z.filter (fun x => x ∈ N y) = Z ∩ N y := by ext; simp
      simp [eq]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [←sum_filter]
      simp

theorem successor (W Z L : Finset V) (N : V → Finset V) (r : V → ℕ)
    (K j t : ℕ) (sz : L.card ≤ K) (sub : Z ⊆ L)
    (nei : ∀ y ∈ W, N y ⊆ L)
    (deg : ∀ y ∈ W, K ≤ (N y).card + r y)
    (fail : ∀ x ∈ Z, (W.filter fun y => x ∈ N y).card ≤ j)
    (gain : Z.card * j < W.card * (Z.card - t)) :
    ∃ y ∈ W, t < r y := by
  by_contra! small
  have low : ∑ _y ∈ W, (Z.card - t) ≤ ∑ y ∈ W, (Z ∩ N y).card := by
    apply sum_le_sum
    intro y hy
    have := residual (nei y hy) sub sz (deg y hy)
    have := small y hy
    omega
  have up : ∑ x ∈ Z, (W.filter fun y => x ∈ N y).card ≤ ∑ _x ∈ Z, j :=
    sum_le_sum fail
  rw [incidence, sum_const] at low
  rw [sum_const] at up
  exact gain.not_ge (low.trans up)
end E580.Mobile
