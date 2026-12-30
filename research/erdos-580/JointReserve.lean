import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
Erdos 580. Joint selection of the complement and the reserve.
Rafael Jerônimo de Lima e Silva with Codex.
Inputs include a bound for failure of the short embedding, a mean
incidence bound and the exceptional event estimate.
-/

namespace E580.JointReserve

open Finset

/-- Aggregate the failure cap and the loopless incidence bound. -/
theorem splitBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bad : Finset ι) (z : ι → ℚ) (t d : ℚ)
    (outside : ∀ i ∉ bad, z i ≤ t * (t - 1 - d))
    (loopless : ∀ i, z i ≤ t * (2 * t - 1)) :
    (∑ i, z i) ≤ (Fintype.card ι : ℚ) * (t * (t - 1 - d)) +
      (bad.card : ℚ) * (t * (t + d)) := by
  calc
    _ ≤ ∑ i, (t * (t - 1 - d) + if i ∈ bad then t * (t + d) else 0) := by
      apply sum_le_sum
      intro i _
      by_cases h : i ∈ bad
      · rw [if_pos h]
        linarith only [loopless i]
      · rw [if_neg h, add_zero]
        exact outside i h
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp

/-- No independence of incidences and the exceptional event is required.
The strict fraction (t + K*d)/(K*(t+d)) is written without division. -/
theorem sameChoice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bad : Finset ι) (z : ι → ℚ) (K t d : ℚ) (hK : 0 < K) (ht : 0 < t)
    (loopless : ∀ i, z i ≤ t * (2 * t - 1))
    (mean : (Fintype.card ι : ℚ) * (K * t * (t - 1) + t ^ 2) ≤ K * ∑ i, z i)
    (small : (bad.card : ℚ) * K * (t + d) <
      (Fintype.card ι : ℚ) * (t + K * d)) :
    ∃ i, i ∉ bad ∧ t * (t - 1 - d) < z i := by
  by_contra! no
  have h := mul_le_mul_of_nonneg_left (splitBound bad z t d no loopless) hK.le
  have g := mul_lt_mul_of_pos_left small ht
  linarith only [g, h, mean]

/-- Compression of a subtree with total removed excess e. -/
theorem shortCap (a c s e beta R K a' c' : ℤ)
    (cols : c + 1 + beta = a) (rows' : a' + s = a) (cols' : c' + s = c + e) :
    (K - R) - 1 - (2 * a' + c' - 3) =
      K + 3 - 3 * a + (3 * s - R + beta - e) := by
  omega

/-- Track h distinct charged ancestors even when several external
rows have the same last trunk ancestor. -/
theorem exhaustion (a r h beta m p clean s e : ℕ)
    (lower : a ≤ clean + r + h + beta + 3 * m + 1)
    (capture : clean + e ≤ s + 2 * p) :
    a + e ≤ s + beta + r + h + 3 * m + 1 + 2 * p := by
  omega

theorem finiteSlack (a s R K beta e : ℚ)
    (ha : 0 < a) (hk : 278 * a ≤ 100 * K)
    (hs : 31 * a ≤ 100 * s) (hr : 100 * R ≤ 226 * s + 100)
    (he : e ≤ beta) :
    let d := K + 3 - 3 * a + (3 * s - R + beta - e)
    47 / 5000 * a + 2 ≤ d ∧ K - R < 249 * d := by
  dsimp
  constructor <;> linarith

theorem finiteTolerance (K t d : ℚ) (hK : 0 < K) (ht : 0 < t) (h : t < 249 * d) :
    K * (t + d) < 250 * (t + K * d) := by
  linarith only [mul_lt_mul_of_pos_left h hK, ht]

theorem twoMargins (d k : ℚ) (hd : 0 < d) (hk : 0 < k) (h : 10 * k < 1 - 3 * d) :
    d + k / 2 < (1 - k) * (d + k) ∧ d + 9 * k < (1 - k) * (1 - 2 * d) := by
  constructor
  · have g : d + k < 1 / 2 := by linarith
    linarith only [mul_lt_mul_of_pos_left g hk]
  · linarith only [h, mul_pos hk hd]

/-- Lists of length at least the number of requests admit an injection. -/
theorem assignSlots {V : Type*} [DecidableEq V] {n : ℕ} (opts : Fin n → Finset V)
    (enough : ∀ i, n ≤ (opts i).card) :
    ∃ f : Fin n → V, Function.Injective f ∧ ∀ i, f i ∈ opts i := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' opts).mp
  intro s
  rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [h]
  have hcard : s.card ≤ n := by simpa using s.card_le_univ
  exact hcard.trans ((enough i).trans (card_le_card (subset_biUnion_of_mem opts hi)))

/-- The connector lists can depend on the entire selected bridge assignment. -/
theorem restoreSlots {V : Type*} [DecidableEq V] (p : ℕ)
    (B : Fin (2 * p) → Finset V) (W : (Fin (2 * p) → V) → Fin (4 * p) → Finset V)
    (hb : ∀ i, 2 * p ≤ (B i).card)
    (hw : ∀ b, Function.Injective b → (∀ i, b i ∈ B i) → ∀ j, 4 * p ≤ (W b j).card)
    (sep : ∀ b i j, Disjoint (B i) (W b j)) :
    ∃ (b : Fin (2 * p) → V) (w : Fin (4 * p) → V),
      Function.Injective b ∧ (∀ i, b i ∈ B i) ∧
      Function.Injective w ∧ (∀ j, w j ∈ W b j) ∧ ∀ i j, b i ≠ w j := by
  obtain ⟨b,hbi,hbm⟩ := assignSlots B hb
  obtain ⟨w,hwi,hwm⟩ := assignSlots (W b) (hw b hbi hbm)
  refine ⟨b,w,hbi,hbm,hwi,hwm,?_⟩
  intro i j heq
  exact disjoint_left.mp (sep b i j) (hbm i) (heq.symm ▸ hwm j)

end E580.JointReserve
