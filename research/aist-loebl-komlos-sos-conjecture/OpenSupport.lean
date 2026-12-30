import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith

/-!
# Open supports, two reserved columns and free two-edge connections

Rafael Jeronimo de Lima e Silva (@rafajero) with OpenAI Codex, 2026.
The two-reserve argument adapts the incidence forest method of OI17.
These are auxiliary results. The tree decomposition and its embedding
are separate written arguments.
-/

namespace OpenSupport
open Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- When a first column misses u rows, discard that column and the other
columns lost on these u rows. More than a-u candidates remain. -/
theorem second_budget (K a s u : ℤ) (hk : s*s ≤ K) (ha : 2*a ≤ K)
    (hs : 5 ≤ s) (hu : 2*u ≤ s) : a-u < K-1-u*(s-1) := by
  linarith only [hk, ha, hs, mul_le_mul_of_nonneg_right hu (show 0 ≤ s-2 by omega)]

/-- Bound the number t of large requests from their total excess. -/
theorem large_count (K s L t : ℤ) (hs : 5 ≤ s) (hl : s ≤ L+1)
    (high : K < (L+2)*s) (budget : 2*t*L ≤ K-2) : 2*t ≤ s+1 := by
  by_contra! bad
  linarith only [high, budget, hl, mul_le_mul_of_nonneg_right
    (show s+2 ≤ 2*t by omega) (show 0 ≤ L by omega)]

/-- Direct lower bound on the small-request menus, with m = floor (K/s).
The residual product (e-1)(m-2-e) is the concavity correction. -/
theorem small_menu (K s m e : ℤ) (hs : 5 ≤ s) (hm : 5 ≤ m)
    (lo : m*s ≤ K) (hi : K < (m+1)*s) (he : 1 ≤ e) (limit : e ≤ m-2) :
    K ≤ 2*e*(K-(e+1)*s) := by
  have a := mul_nonneg (show 0 ≤ e-1 by omega) (show 0 ≤ m-2-e by omega)
  linarith only [hi, mul_le_mul_of_nonneg_left lo (show 0 ≤ e by omega),
    mul_nonneg a (show 0 ≤ s by omega),
    mul_nonneg (show 0 ≤ m-5 by omega) (show 0 ≤ s by omega)]

theorem omit_bound (S P : Finset W) (no : ∀ i ∈ S, i ∉ P) :
    S.card + P.card ≤ (S ∪ P).card := by
  rw [card_union_of_disjoint (disjoint_left.mpr no)]

/-- Hall for two reserved families P,Q. The light roles R and the second
family Q need not exhaust the rows. The remaining constrained roles fit
even with the smallest menu. -/
theorem two_reserves [Fintype W] (X : Finset V) (L : W → Finset V)
    (P Q R : Finset W) (h d c : ℕ)
    (size : Fintype.card W = X.card)
    (pbig : h ≤ P.card) (qbig : h ≤ Q.card) (rbig : d ≤ R.card)
    (light : ∀ i ∈ R, X.card ≤ (L i).card + h)
    (second : ∀ i ∈ Q, X.card ≤ (L i).card + d)
    (joint : ∀ i ∈ P, ∀ j ∈ Q, X ⊆ L i ∪ L j)
    (few : (univ \ (R ∪ Q)).card ≤ c)
    (floorBound : ∀ i, c ≤ (L i).card) :
    ∃ f : W → V, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  have hall : ∀ S : Finset W, S.card ≤ (S.biUnion L).card := by
    intro S
    have incl (i : W) (hi : i ∈ S) : L i ⊆ S.biUnion L :=
      fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩
    have bound (U : Finset W) (avoids : ∀ i ∈ S, i ∉ U) :
        S.card + U.card ≤ X.card :=
      (omit_bound S U avoids).trans ((card_le_univ _).trans_eq size)
    by_cases hr : ∃ i ∈ S, i ∈ R
    · obtain ⟨i, hi, ri⟩ := hr
      have f := light i ri
      have g := card_le_card (incl i hi)
      by_cases hp : ∃ j ∈ S, j ∈ P
      · obtain ⟨j, hj, pj⟩ := hp
        by_cases hq : ∃ k ∈ S, k ∈ Q
        · obtain ⟨k, hk, qk⟩ := hq
          exact (card_le_univ S).trans (size.le.trans (card_le_card
            ((joint j pj k qk).trans (union_subset (incl j hj) (incl k hk)))))
        push Not at hq
        have := bound Q hq
        omega
      push Not at hp
      have := bound P hp
      omega
    push Not at hr
    by_cases hq : ∃ i ∈ S, i ∈ Q
    · obtain ⟨i, hi, qi⟩ := hq
      have := bound R hr
      have := second i qi
      have := card_le_card (incl i hi)
      omega
    push Not at hq
    rcases eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
    · simp
    have sub : S ⊆ univ \ (R ∪ Q) := fun j hj =>
      mem_sdiff.mpr ⟨mem_univ _, fun y => (mem_union.mp y).elim (hr j hj) (hq j hj)⟩
    exact (card_le_card sub).trans (few.trans
      ((floorBound i).trans (card_le_card (incl i hi))))
  exact (all_card_le_biUnion_card_iff_existsInjective' L).mp hall

/-- The dominant column can be moved across the bipartition. -/
theorem flip_budget (K a s delta j : ℤ) (hs : 5 ≤ s)
    (hk : s*s ≤ K) (ha : 2*a ≤ K) (hd : 4 ≤ delta)
    (hu : 2*delta < s) (size : s*(delta+1) ≤ a) (hj : j ≤ delta-3) :
    s+2*j ≤ a+1 ∧ a < K-(delta-2)*s ∧ 4*delta ≤ a := by
  have h := mul_le_mul_of_nonneg_right hu.le (show 0 ≤ s by omega)
  have g := mul_le_mul_of_nonneg_right hs (show 0 ≤ delta+1 by omega)
  constructor
  · linarith only [g, size, hj, hd, mul_nonneg
      (show 0 ≤ s-5 by omega) (show 0 ≤ delta by omega), hs]
  constructor
  · linarith only [h, ha, hk, hs]
  · linarith only [size, g, hd]

/-- A high isolated inside the row set has all its neighbors in the board. -/
theorem open_board (X U A B : Finset V) (K s : ℕ) (a : A ⊆ U)
    (b : B ⊆ U) (sep : Disjoint A X) (da : K ≤ A.card) (db : K ≤ B.card)
    (small : U.card ≤ K+s) :
    K ≤ (U \ X).card ∧ ((U \ X) \ B).card ≤ s := by
  have sub : A ⊆ U \ X := fun _ hx => mem_sdiff.mpr ⟨a hx, disjoint_left.mp sep hx⟩
  refine ⟨da.trans (card_le_card sub), ?_⟩
  have := card_sdiff_add_card_eq_card b
  have inc : (U \ X) \ B ⊆ U \ B := fun _ hy =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hy).1).1, (mem_sdiff.mp hy).2⟩
  have := card_le_card inc
  omega

/-- Either a small open support has an isolated row, or the closed
support is already small. Both alternatives may be excluded separately. -/
theorem expansion (X U : Finset V) (K s : ℕ)
    (closed : K+s < (U ∪ X).card)
    (isolated : (∃ x ∈ X, x ∉ U) → K+s < U.card) : K+s < U.card := by
  by_cases sub : X ⊆ U
  · rw [union_eq_left.mpr sub] at closed
    exact closed
  exact isolated (not_subset.mp sub)

/-- Only forbidden sites inside the actual intersection count. -/
theorem free_middle (A B F : Finset V) (K n s : ℕ)
    (deg : K ≤ A.card) (large : K+s < B.card)
    (order : (A ∪ B).card ≤ n) :
    2*K+s+1 ≤ n + ((A ∩ B) ∩ F).card + ((A ∩ B) \ F).card := by
  have := card_union_add_card_inter A B
  have := card_sdiff_add_card_inter (A ∩ B) F
  omega

theorem exact_bridge (N : V → Finset V) (Q F : Finset V) (x : V) (K n s : ℕ)
    (noLoops : ∀ u, u ∉ N u) (out : x ∉ Q)
    (deg : K ≤ (N x).card) (large : K+s < (Q.biUnion N).card)
    (order : (N x ∪ Q.biUnion N).card ≤ n)
    (cost : n + ((N x ∩ Q.biUnion N) ∩ F).card ≤ 2*K+s) :
    ∃ y z, y ∉ F ∧ z ∈ Q ∧ y ∈ N x ∧ y ∈ N z ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  have := free_middle _ _ F _ _ _ deg large order
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < ((N x ∩ Q.biUnion N) \ F).card by omega)
  obtain ⟨h, free⟩ := mem_sdiff.mp hy
  obtain ⟨hx, hq⟩ := mem_inter.mp h
  obtain ⟨z, hz, yz⟩ := mem_biUnion.mp hq
  exact ⟨y, z, free, hz, hx, yz, fun e => noLoops x (e ▸ hx),
    fun e => noLoops z (e ▸ yz), fun e => out (e ▸ hz)⟩

end OpenSupport
