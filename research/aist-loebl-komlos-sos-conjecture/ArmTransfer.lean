import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Transferring short arms and balancing the remaining incidences
Rafael Jeronimo de Lima e Silva (@rafajero) with OpenAI Codex, 2026.

Local finite-set lemmas for tree embeddings, building on the two-endpoint
switch and the terminal Hall argument of OI14. The hypotheses of the
individual lemmas are explicit. This file does not prove the host conjecture.
-/

namespace ArmTransfer
open Finset

variable {V W : Type*} [DecidableEq V]

/-- A common middle site outside the selected block and its opposite high set. -/
theorem outside_bridge (A B X H : Finset V) (K : ℕ)
    (ha : K ≤ A.card) (hb : K ≤ B.card) (small : (A ∪ B).card < 2*K)
    (sepA : Disjoint A H) (sepB : Disjoint B X) :
    ∃ y ∈ A ∩ B, y ∉ X ∪ H := by
  have eq := card_union_add_card_inter A B
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨a, b⟩ := mem_inter.mp hy
  exact ⟨y, hy, fun h => (mem_union.mp h).elim
    (disjoint_left.mp sepB b) (disjoint_left.mp sepA a)⟩

/-- Turn the unused high site into the leaf, with an unused common neighbor. -/
theorem flip_arm (Y A B : Finset V) (p : ℕ)
    (left : (Y \ A).card ≤ p) (right : (Y \ B).card ≤ p) (room : 2*p < Y.card) :
    ∃ y ∈ Y, y ∈ A ∧ y ∈ B := by
  obtain ⟨y, hy, out⟩ := exists_mem_notMem_of_card_lt_card
    (show ((Y \ A) ∪ (Y \ B)).card < Y.card from
      lt_of_le_of_lt (card_union_le _ _) (by omega))
  simp only [mem_union, mem_sdiff, hy, true_and, not_or, not_not] at out
  exact ⟨y, hy, out⟩

/-- A weighted choice among sites. At most a third of the options can miss
any fixed row, hence one option has nonpositive total linear drift. -/
theorem low_drift (X : Finset V) (P : Finset W) (B : W → Finset V)
    (d : V → ℤ) (b : ℤ) (hb : 0 ≤ b) (hs : P.Nonempty)
    (hd : ∀ x ∈ X, 0 ≤ d x)
    (few : ∀ x ∈ X, 3 * (P.filter fun y => x ∈ B y).card ≤ P.card) :
    ∃ y ∈ P, (∑ x ∈ X, ((if x ∈ B y then 6*b*d x else 0) - 2*b*d x)) ≤ 0 := by
  let f (y : W) (x : V) := (if x ∈ B y then 6*b*d x else 0) - 2*b*d x
  have line (x : V) (hx : x ∈ X) : ∑ y ∈ P, f y x ≤ 0 := by
    dsimp [f]
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h : 3 * ((P.filter fun y => x ∈ B y).card : ℤ) ≤ P.card := by
      have := few x hx
      omega
    have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hb (hd x hx))
    linarith only [h']
  have bound : ∑ y ∈ P, ∑ x ∈ X, f y x ≤ ∑ _y ∈ P, (0 : ℤ) := by
    rw [sum_comm, sum_const_zero]
    exact sum_nonpos line
  exact exists_le_of_sum_le hs bound

/-- Clipping at zero can only reduce the quadratic contribution. -/
theorem clipped_square (d b : ℤ) (m : Prop) [Decidable m] :
    (max 0 (d + if m then 2*b else -b))^2 ≤
      d^2 + ((if m then 6*b*d else 0) - 2*b*d) +
        (b^2 + if m then 3*b^2 else 0) := by
  have h : ∀ s : ℤ, (max 0 s)^2 ≤ s^2 := by
    intro s
    rcases le_total 0 s with hs | hs
    · rw [max_eq_right hs]
    · rw [max_eq_left hs]
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg s
  by_cases hm : m
  · simp only [if_pos hm]
    linarith only [h (d + 2*b)]
  · simp only [if_neg hm]
    linarith only [h (d + -b)]

/-- One step of the quadratic estimate. The option set can depend on all
previous steps. The coefficient is independent of the number of steps. -/
theorem balance_step (X : Finset V) (P : Finset W) (B : W → Finset V)
    (d : V → ℤ) (b : ℤ) (p : ℕ) (hb : 0 ≤ b) (hs : P.Nonempty)
    (hd : ∀ x ∈ X, 0 ≤ d x) (rows : ∀ y ∈ P, (X.filter fun x => x ∈ B y).card ≤ p)
    (few : ∀ x ∈ X, 3 * (P.filter fun y => x ∈ B y).card ≤ P.card) :
    ∃ y ∈ P, (∑ x ∈ X, (max 0 (d x + if x ∈ B y then 2*b else -b))^2) ≤
      (∑ x ∈ X, (d x)^2) + ((X.card : ℤ) + 3*p)*b^2 := by
  obtain ⟨y, hy, dr⟩ := low_drift X P B d b hb hs hd few
  refine ⟨y, hy, ?_⟩
  apply le_trans (sum_le_sum fun x (_ : x ∈ X) => clipped_square (d x) b (x ∈ B y))
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h : ((X.filter fun x => x ∈ B y).card : ℤ) ≤ p := by
    have := rows y hy
    omega
  linarith only [dr, mul_le_mul_of_nonneg_right h (sq_nonneg b)]

/-- In a nearly full bipartite board it suffices to have enough good sites.
The other sites can be left to flexible roles or vacancies. -/
theorem terminal_matching [Fintype W] [DecidableEq W]
    (M G : Finset V) (L : W → Finset V) (p : ℕ)
    (sub : ∀ i, L i ⊆ M) (many : Fintype.card W ≤ G.card)
    (row : ∀ i, M.card ≤ (L i).card + p)
    (col : ∀ x ∈ G, Fintype.card W + p ≤
      M.card + (univ.filter fun i => x ∈ L i).card) :
    ∃ f : W → V, Function.Injective f ∧ ∀ i, f i ∈ M ∧ f i ∈ L i := by
  have hall : ∀ s : Finset W, s.card ≤ (s.biUnion L).card := by
    intro s
    rcases eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
    · simp
    by_cases h : s.card + p ≤ M.card
    · have le := card_le_card (show L i ⊆ s.biUnion L from
        fun x hx => mem_biUnion.mpr ⟨i, hi, hx⟩)
      have := row i
      omega
    have inc : G ⊆ s.biUnion L := by
      intro x hx
      have hcol := col x hx
      have co := card_sdiff_add_card_eq_card (subset_univ s)
      rw [card_univ] at co
      by_contra no
      have small : (univ.filter fun j => x ∈ L j) ⊆ univ \ s := by
        intro j hj
        exact mem_sdiff.mpr ⟨mem_univ _, fun hjs =>
          no (mem_biUnion.mpr ⟨j, hjs, (mem_filter.mp hj).2⟩)⟩
      have := card_le_card small
      omega
    exact (card_le_univ s).trans (many.trans (card_le_card inc))
  obtain ⟨f, inj, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  exact ⟨f, inj, fun i => ⟨sub i (ok i), ok i⟩⟩

/-- Quadratic slack for the exceptional-site count. T is the number of
simple terminals away from the distinguished parent. -/
theorem moment_gap (r p T h w : ℤ) (hw : 1 ≤ w) (hh : 0 ≤ h)
    (hw' : h + w ≤ p) (hr : 9*p ≤ r + 3)
    (ht : r + 1 ≤ T + 3*p + 2*h + w) :
    0 < 2*T - 3*(p-h-w) ∧
    (r + 3*p)*T < (2*T - 3*(p-h-w))^2 := by
  have ht' : 0 < T := by omega
  have lin : r + 3*p < 4*T - 12*(p-h-w) := by omega
  refine ⟨by omega, ?_⟩
  linarith only [mul_lt_mul_of_pos_right lin ht', sq_nonneg (p-h-w)]

omit [DecidableEq V] in
/-- Convert the potential budget into a strict bound on the bad set. -/
theorem bad_sites (X B : Finset V) (d : V → ℤ) (w M R : ℤ)
    (sub : B ⊆ X) (hw : 0 < w) (hm : 0 ≤ M)
    (bad : ∀ x ∈ B, M ≤ d x)
    (cost : (∑ x ∈ X, (d x)^2) ≤ w * R) (gap : R < M^2) :
    (B.card : ℤ) < w := by
  have lower : (∑ _x ∈ B, M^2) ≤ ∑ x ∈ B, (d x)^2 := by
    apply sum_le_sum
    intro x hx
    have le := bad x hx
    nlinarith only [hm, le]
  rw [sum_const, nsmul_eq_mul] at lower
  have upper := sum_le_sum_of_subset_of_nonneg sub
    (f := fun x => (d x)^2) (fun x _ _ => sq_nonneg (d x))
  by_contra! no
  have opp := mul_le_mul_of_nonneg_right no (sq_nonneg M)
  linarith only [lower, upper, cost, opp, mul_lt_mul_of_pos_left gap hw]

/-- If a maximum packing of disjoint forks has size m < q-1, then
l=r-2m free rows and the endpoints at all but b of the m used columns
must have disjoint unused neighborhoods, an impossibility. -/
theorem fork_contradiction (r q m l b : ℤ)
    (hq : 5 ≤ q) (hr : 3*q ≤ r) (hm : m + 2 ≤ q)
    (hl : l + 2*m = r) (hb : 0 ≤ b)
    (count : l*(q+1) ≤ 2*r+q+1-m + (m-b)*l + 3*b)
    (packing : (r-2*b)*(q+1-m) ≤ 2*r+q+1-m) : False := by
  have free : q + 4 ≤ l := by omega
  have cap : (q-m-2)*(l-1) ≥ 0 := mul_nonneg (by omega) (by omega)
  have few : b ≤ 2 := by
    by_contra! h
    have h' : 0 ≤ (b-3)*(l-3) := mul_nonneg (by omega) (by omega)
    nlinarith only [count, cap, h', free, hl, hm]
  have big : 0 ≤ (q-m-2)*(r-2*b-1) := mul_nonneg (by omega) (by omega)
  have small : r ≤ 6*b+3 := by linarith only [big, packing]
  have eq : b = 2 ∧ r = 15 ∧ q = 5 := by omega
  obtain ⟨rfl, rfl, rfl⟩ := eq
  linarith only [count, cap, free, hl, hm]

/-- Number of choices throughout the sparse internal skeleton. -/
theorem skeleton_room (r q p h t leaves : ℕ)
    (hr : q + 8*p ≤ r+2)
    (ht : r + 2 ≤ t + 3*p) (hl : t ≤ leaves) (hh : h < p) :
    4*p + q + h ≤ leaves + 1 ∧ 4*p ≤ t ∧ 2*h+1 < t := by omega

/-- Cost of one step in the simple-terminal ledger. -/
theorem drift_floor (d b t a : ℤ) (h : 2*t-3*a ≤ d)
    (lost : Prop) [Decidable lost] :
    2*(t+b)-3*(a + if lost then 0 else b) ≤
    max 0 (d + if lost then 2*b else -b) := by
  apply le_max_of_le_right
  by_cases hm : lost <;> simp [hm] <;> omega

/-- A small closed support forces a wide subboard with bounded column loss. -/
theorem support_count (r s p q bad : ℤ) (hp : 0 ≤ p)
    (total : bad*(p+1) ≤ r*(s-1))
    (room : r*(s-1) < (p+1)*(s+q+1)) : bad ≤ s+q := by
  by_contra! h
  linarith only [total, room, mul_le_mul_of_nonneg_left
    (show s+q+1 ≤ bad by omega) (show 0 ≤ p+1 by omega)]

/-- Produce the transversal from the weighted budget. The nonflexible
columns are the roles of W. The remaining positions are for the other arms. -/
theorem balanced_transversal [Fintype W] [DecidableEq W]
    (X M : Finset V) (L : W → Finset V) (p h w T : ℕ) (d : V → ℤ)
    (mX : M ⊆ X) (sub : ∀ i, L i ⊆ M)
    (room : Fintype.card W + w + h ≤ M.card + 1)
    (row : ∀ i, M.card ≤ (L i).card + p)
    (hw : 1 ≤ w) (hp : h + w ≤ p) (hr : 9*p ≤ X.card + 3)
    (ht : X.card + 1 ≤ T + 3*p + 2*h + w)
    (cost : (∑ x ∈ X, (d x)^2) ≤ (w : ℤ) * (((X.card : ℤ) + 3*p)*T))
    (floorBound : ∀ x ∈ M,
      2*(T : ℤ) - 3*((univ.filter fun i => x ∈ L i).card : ℤ) ≤ d x) :
    ∃ f : W → V, Function.Injective f ∧ ∀ i, f i ∈ M ∧ f i ∈ L i := by
  let B := M.filter fun x => h + w + (univ.filter fun i => x ∈ L i).card ≤ p
  have bm : B ⊆ M := filter_subset _ _
  obtain ⟨pos, gap⟩ := moment_gap X.card p T h w (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have card : (B.card : ℤ) < w := by
    apply bad_sites X B d w _ _ (bm.trans mX) (by omega) pos.le _ cost gap
    intro x hx
    have b := (mem_filter.mp hx).2
    have lo := floorBound x (bm hx)
    omega
  apply terminal_matching M (M \ B) L p sub _ row
  · intro x hx
    obtain ⟨xm, no⟩ := mem_sdiff.mp hx
    have good : ¬ h + w + (univ.filter fun i => x ∈ L i).card ≤ p :=
      fun ha => no (mem_filter.mpr ⟨xm, ha⟩)
    omega
  · have := card_sdiff_add_card_eq_card bm
    omega

/-- The small-leaf trimming bound allows p to vary. -/
theorem forest_budgets (r q p l delta c ea eb : ℕ)
    (hp : 1 ≤ p) (bound : 2*q + 6*p ≤ r + 3)
    (hl : l < q) (hex : eb + delta + 1 = l)
    (hs : ea + eb + 3 ≤ q) :
    3*p + eb + 2*(q-l) + delta ≤ r ∧
    (if c ≤ 4 then 5*p else 6*p) + ea + q ≤ r := by
  split <;> omega

/-- Integer slack for the closed-support corollary with p=floor(r/12)
and q=floor(r/4). -/
theorem linear_cut (r p q s : ℤ) (hr : 60 ≤ r)
    (ph : 12*p ≤ r) (pl : r < 12*(p+1)) (qh : 4*q ≤ r) (ql : r < 4*(q+1))
    (hs : 1 ≤ s) (size : 44*(s-1) ≤ r) :
    5 ≤ p ∧ 5 ≤ q ∧ 3*q ≤ r ∧ 2*q + 6*p ≤ r + 3 ∧
    q + 8*p ≤ r + 2 ∧ 9*p ≤ r + 3 ∧ s-1 ≤ p ∧
    r*(s-1) < (p+1)*(s+q+1) := by
  have a : 12*(s-1) < s+q+1 := by omega
  have b := mul_lt_mul_of_pos_left a (show 0 < p+1 by omega)
  have c := mul_le_mul_of_nonneg_right pl.le (show 0 ≤ s-1 by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  linarith only [b, c]

end ArmTransfer
