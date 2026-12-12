import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace SumnerLowDegree.MixedBlock

/-- Every input parent occurs in the core. The parents strictly after a chosen
input parent are unavailable to its prefix, along with the parent itself. -/
theorem prefix_with_parent_credit {V : Type} [DecidableEq V]
    (C A : Finset V) (sub : A ⊆ C) (r : V → ℤ)
    {x : V} (req : V → ℕ) (positive : ∀ v ∈ A, 1 ≤ req v) :
    (C.filter fun v => r v < r x).card ≤
      2 * (∑ v ∈ A.filter (fun v => r v < r x), req v) + (C.card - A.card) := by
  let P := C.filter (fun v => r v < r x)
  let B := A.filter (fun v => r v < r x)
  have hsub : B ⊆ P := filter_subset_filter _ sub
  have hrest : P \ B ⊆ C \ A := by
    intro v hv
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hv
    obtain ⟨hc, hr⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨hc, fun ha => hn (mem_filter.mpr ⟨ha, hr⟩)⟩
  have hc := card_sdiff_of_subset sub
  have hp := card_sdiff_of_subset hsub
  have hn := card_le_card hrest
  have hle : B.card ≤ ∑ v ∈ B, req v := by
    simpa using (sum_le_sum (s := B) (f := fun _ => 1) (g := req)
      (fun v hv => positive v (mem_filter.mp hv).1))
  change P.card ≤ 2 * (∑ v ∈ B, req v) + (C.card - A.card)
  omega

/-- A fixed central block and the two exterior sides fit after expanding
input components to Hall requests and expanding outgoing attachments. -/
theorem split_capacity {c M P Q a r eIn eOut : ℕ}
    (core : 1 ≤ c) (inParents : r ≤ c) (outParents : a ≤ Q)
    (budget : M + 1 + 2 * (eIn + eOut) ≤ a + r) :
    ∃ L R : ℕ,
      L + M + R = 2 * (c + P + Q) - 2 ∧
      L = 2 * (P + eIn) + (c - r) ∧
      2 * (Q + eOut) + c ≤ R + a + 1 := by
  let L := 2 * (P + eIn) + (c - r)
  let R₀ := 2 * (Q + eOut) + c - a - 1
  have need : L + M + R₀ ≤ 2 * (c + P + Q) - 2 := by
    dsimp [L, R₀]
    omega
  refine ⟨L, 2 * (c + P + Q) - 2 - (L + M), by omega, rfl, ?_⟩
  dsimp [R₀] at need
  omega

/-- The out-arborescence width of Dross and Havet gives a condition
in terms of the actual number of tips in the central tree. -/
theorem tree_width_budget {c k a r eIn eOut : ℕ}
    (tips : 1 ≤ k) (h : c + k + 2 * (eIn + eOut) ≤ a + r) :
    c + k - 1 + 1 + 2 * (eIn + eOut) ≤ a + r := by omega

/-- Invoking smaller-order Sumner just for a central tree of order c. -/
theorem induction_width_budget {c a r eIn eOut : ℕ}
    (core : 2 ≤ c) (h : 2 * c - 1 + 2 * (eIn + eOut) ≤ a + r) :
    (2 * c - 2) + 1 + 2 * (eIn + eOut) ≤ a + r := by omega

/-- Two expanded sides can use the interleaving argument with one extra
slot, or use the equal-width case when the central gap count is even. -/
theorem split_two_sides {c M P Q aMinus aPlus eMinus ePlus : ℕ}
    (core : 1 ≤ c) (inParents : aMinus ≤ P) (outParents : aPlus ≤ Q)
    (budget : M + 2 * (eMinus + ePlus) + 1 ≤ aMinus + aPlus ∨
      (M + 2 * (eMinus + ePlus) ≤ aMinus + aPlus ∧ (M - c) % 2 = 0)) :
    ∃ L R : ℕ,
      L + M + R = 2 * (c + P + Q) - 2 ∧
      2 * (P + eMinus) + c ≤ L + aMinus + 1 ∧
      2 * (Q + ePlus) + c ≤ R + aPlus + 1 ∧
      (2 * (Q + ePlus) + c ≤ R + aPlus ∨ (M - c) % 2 = 0) := by
  let L := 2 * (P + eMinus) + c - aMinus - 1
  have hL : L + aMinus + 1 = 2 * (P + eMinus) + c := by
    dsimp [L]
    omega
  have enough : L + M ≤ 2 * (c + P + Q) - 2 := by
    rcases budget with strong | ⟨weak, _⟩ <;> omega
  refine ⟨L, 2 * (c + P + Q) - 2 - (L + M), by omega, by omega, ?_, ?_⟩
  · rcases budget with strong | ⟨weak, _⟩ <;> omega
  · rcases budget with strong | ⟨_, parity⟩
    · left
      omega
    · exact Or.inr parity

/-- In the centroid residual, every tip of the inward core and the
centroid itself have an outward continuation. -/
theorem centroid_budget {i k s d E : ℕ} (tips : 1 ≤ k)
    (h : i + 2 * E ≤ s + 1 + d) :
    (i + k - 1) + 2 * E + 1 ≤ (s + k + 1) + d := by omega

#print axioms prefix_with_parent_credit
#print axioms split_capacity
#print axioms tree_width_budget
#print axioms induction_width_budget
#print axioms split_two_sides
#print axioms centroid_budget
end SumnerLowDegree.MixedBlock
