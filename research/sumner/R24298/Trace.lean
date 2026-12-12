import Extension
open Finset
namespace SumnerLowDegree.Windows

/-- Trace of the left-to-right pass. C consists of fixed sites. Each other
occupied site has an earlier owner. d is the final request, N if unfinished.
first states that an earlier winning opportunity was already occupied. -/
structure Trace (N r : ℕ) (C H A : Finset ℕ) (d owner : ℕ → ℕ)
    (win : ℕ → ℕ → Prop) : Prop where
  fixed : C ⊆ range r ∩ H
  sub : A ⊆ H
  later : ∀ x ∈ A, x < d x
  last : ∀ x ∈ A, d x < N → d x ∈ H ∧ d x ∉ C ∧ owner (d x) = x
  parent : ∀ j ∈ H, j ∉ C → owner j ∈ A ∧ owner j < j ∧ j ≤ d (owner j)
  first : ∀ x ∈ A, ∀ j, x < j → j < d x → j < N → win x j →
    j ∈ H ∧ (j ∈ C ∨ owner j ≤ x)

variable {N r : ℕ} {C H A : Finset ℕ} {d owner : ℕ → ℕ} {win : ℕ → ℕ → Prop}

theorem active_before_gap (T : Trace N r C H A d owner win)
    (failure : ∃ x ∈ A, d x = N)
    (i : ℕ) (lt : i < N) (past : r ≤ i) (_free : i ∉ H) :
    ∃ l ∈ A, l < i ∧ i ≤ d l := by
  obtain ⟨x,hx,e⟩ := failure
  suffices ∀ z ∈ A, i ≤ d z → ∃ l ∈ A, l < i ∧ i ≤ d l from this x hx (by omega)
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro hz le
    by_cases h : z < i
    · exact ⟨z,hz,h,le⟩
    have nc : z ∉ C := fun m => h (lt_of_lt_of_le
      (mem_range.mp (mem_inter.mp (T.fixed m)).1) past)
    obtain ⟨ha,hb,hc⟩ := T.parent z (T.sub hz) nc
    exact ih (owner z) hb ha (by omega)

theorem pass_complete [DecidableRel win] (T : Trace N r C H A d owner win)
    (half : ∀ l i, l < i → i < N →
      (Ioc l i).card ≤ 2 * ((Ioc l i).filter (win l)).card)
    (m a : ℕ) (capacity : 2*m + r ≤ N + a + C.card + 1)
    (loss : (∃ x ∈ A, d x = N) → H.card < m ∧ (H \ A).card + a < m) :
    ¬ ∃ x ∈ A, d x = N := by
  intro fail
  apply no_failed_pass N H A d win T.sub T.later (fun x hx h => (T.last x hx h).1)
    _ half (fun l hl j p q t w => (T.first l hl j p q t w).1) _ m a C.card r
    capacity (card_le_card T.fixed) (loss fail).1 (loss fail).2
    (fun i lt past hole => active_before_gap T fail i lt past hole)
  · intro x hx y hy lt eq
    exact (T.last x hx lt).2.2.symm.trans
      ((congrArg owner eq).trans (T.last y hy (by omega)).2.2)
  · intro l hl x hx lx dx lt w
    obtain ⟨_,nc,own⟩ := T.last x hx lt
    have le := (T.first l hl _ (lt_trans lx (T.later x hx)) dx lt w).2.resolve_left nc
    omega

#print axioms active_before_gap
#print axioms pass_complete
end SumnerLowDegree.Windows
