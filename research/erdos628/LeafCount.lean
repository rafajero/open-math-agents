import ExtraPart
namespace E628.Tight77
open Finset E628.Global E628.Block E628.Partners E628.Cross E628.Sync
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C Q T U : Finset V} {g : V → ℕ} {x y r h : V}
variable {J I : Finset (Finset V)}
theorem priceLeaf (a b : ℕ) (cover : 3 ≤ 3*a+b)
    (extra : a = 1 → 0 < b) : 3 ≤ 2*a+b := by
  by_cases h : a = 1
  · have := extra h
    omega
  omega

theorem countLeaf {α β : Type} (L : Finset α) (P : Finset β)
    (a b : α → β → ℕ)
    (cover : ∀ z ∈ L, 3 ≤ 3*(∑ t ∈ P, a z t) + ∑ t ∈ P, b z t)
    (extra : ∀ z ∈ L, (∑ t ∈ P, a z t) = 1 → 0 < ∑ t ∈ P, b z t)
    (cap : ∀ t ∈ P, (∑ z ∈ L, (2*a z t + b z t)) ≤ 2) :
    3*L.card ≤ 2*P.card := by
  have u (z) (m : z ∈ L) : 3 ≤ ∑ t ∈ P, (2*a z t + b z t) := by
    rw [sum_add_distrib,← mul_sum]
    exact priceLeaf _ _ (cover z m) (extra z m)
  have w := sum_le_sum u
  rw [sum_comm (s:=L) (t:=P)] at w
  have h := w.trans (sum_le_sum cap)
  simpa [mul_comm] using h

#print axioms priceLeaf
#print axioms countLeaf
end E628.Tight77
