import StarFive
namespace StarFive
open StarLocal StarHost Finset
open scoped Classical
noncomputable section
variable {H : Type}

/-- A lower envelope suffices. There is no common reference codegree. -/
theorem residualWindow (W : Finset H) (J : H → Finset H)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (D β u B γ : ℝ) (k m : ℕ) (x r e : ℕ → ℝ)
    (pos : 0 < (W.card : ℝ)) (db : 0 < β) (low : β ≤ D-(u+B))
    (base : H → ℝ) (degree : ∀ a, |base a - D| ≤ u)
    (C M : H → H → ℕ → ℝ)
    (start : ∀ a b, 4/5 ≤ C a b 0) (one : r 0 = 1)
    (rate : ∀ i < m, 0 ≤ x i ∧ 2*x i ≤ 1)
    (upd : ∀ i < m, r (i+1) = r i*(1-x i))
    (err : ∀ i < m, 0 ≤ e i)
    (noise : ∀ a b i, i ≤ m → |M a b i| ≤ γ)
    (loss : ∀ a b i, i < m → C a b i - C a b (i+1) ≤
        2*x i*C a b i + e i + (M a b (i+1) - M a b i))
    (budget : (k : ℝ) ≤ (4/5*(r m)^2 - ∑ i ∈ range m, (e i + (x i)^2) - 2*γ - B)*W.card)
    (single : ∀ a, |frac W (J a) - base a| ≤ B)
    (pair : ∀ a b, |frac W (J a ∩ J b) - C a b m| ≤ B) :
    (∃ w : Window W, w.N = nearGraph W J ∧ w.D = D ∧ w.θ = u+B ∧
      w.β = β ∧ w.k = k) ∧
    ∀ a : H, β * size W ≤ ((part W (J a)).card : ℝ) := by
  let ref : H ⊕ (H × H) → ℝ := Sum.elim base fun z => C z.1 z.2 m
  refine tests W J sym ref D β u B k pos db low degree ?_ ?_
  · intro a b
    have h := compensated m (C a b) x r e (M a b) γ (start a b) one rate upd err
      (noise a b) (loss a b) m le_rfl
    exact budget.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right h B) pos.le)
  rintro (a|⟨a,b⟩)
  · exact single a
  exact pair a b
end
end StarFive
