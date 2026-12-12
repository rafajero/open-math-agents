import Windows
open Finset
namespace SumnerLowDegree.Windows
/-- Excludes a failed greedy forest extension, given its positional invariants.
m is the expanded tree order, a the number of parents of external children.
A failed pass misses at least one vertex and at least one non-parent. -/
theorem no_failed_pass (N : ℕ) (H A : Finset ℕ) (d : ℕ → ℕ) (win : ℕ → ℕ → Prop)
    [DecidableRel win] (sub : A ⊆ H)
    (later : ∀ x ∈ A, x < d x)
    (hit : ∀ x ∈ A, d x < N → d x ∈ H)
    (inj : ∀ x ∈ A, ∀ y ∈ A, d x < N → d x = d y → x = y)
    (half : ∀ l i, l < i → i < N →
      (Ioc l i).card ≤ 2 * ((Ioc l i).filter (win l)).card)

    (take : ∀ l ∈ A, ∀ j, l < j → j < d l → j < N → win l j → j ∈ H)
    (priority : ∀ l ∈ A, ∀ x ∈ A, l < x → d x < d l → d x < N → ¬win l (d x))
    (m a c r : ℕ) (capacity : 2*m + r ≤ N + a + c + 1)
    (core : c ≤ (range r ∩ H).card)
    (short : H.card < m) (missing : (H \ A).card + a < m)
    (active : ∀ i < N, r ≤ i → i ∉ H → ∃ l ∈ A, l < i ∧ i ≤ d l) : False := by
  classical
  let B := range r \ H
  have busy : ∀ i < N, i ∉ H → i ∉ B → ∃ l ∈ A, l < i ∧ i ≤ d l := by
    intro i lt hole outside
    exact active i lt (by
      by_contra! small
      exact outside (mem_sdiff.mpr ⟨mem_range.mpr small,hole⟩)) hole
  have cnt := window_count N H A B d win sub later hit inj half busy take priority N le_rfl
  have spent : B.card + (range r ∩ H).card = r := by
    simpa [B] using card_sdiff_add_card_inter (range r) H
  have allpos := card_sdiff_add_card_inter (range N) H
  rw [card_range] at allpos
  have := card_le_card (inter_subset_right (s₁ := range N) (s₂ := H))
  have := card_le_card (show range N ∩ B ⊆ B from inter_subset_right)
  have := card_le_card (show range N ∩ (H \ A) ⊆ H \ A from inter_subset_right)
  omega

theorem incoming_budget {n k a E : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (enough : k + 2 * E ≤ a) (c : ℕ) :
    2*(n+E) + (c+k-1) ≤ (2*n-2) + a + c + 1 := by omega

#print axioms no_failed_pass
#print axioms incoming_budget
end SumnerLowDegree.Windows
