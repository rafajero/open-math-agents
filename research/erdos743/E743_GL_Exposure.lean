import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

-- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 2026-12-18.
-- Restricted permutations and stopped class exposures in bounded-degree forests.
-- Motivation: the large-host H1 of reduction #297272 by @science-prince.
-- Finite estimates. The hypotheses include column and neighbourhood tests,
-- bounds on losses, and laws on live prefixes. No asymptotic packing is claimed.

-- Base.lean
-- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 2026-12-17
-- Verification bundle. See README.md for provenance and open premises.

-- Gram.lean
namespace E743.GL
open Finset
variable {I K : Type*} [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def gramRow (Z : I → I → K) (i k : I) := ∑ j, Z i j * Z k j
def advance (Z : I → I → K) (v : I → K) (j : I) := ∑ i, v i * Z i j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem gramExpansion (Z : I → I → K) (v : I → K) :
    ∑ j, advance Z v j ^ 2 = ∑ i, ∑ k, v i * v k * gramRow Z i k := by
  simp only [advance, gramRow, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring1

theorem gramEnergy (Z : I → I → K) (R : K)
    (hr : ∀ i, ∑ k, |gramRow Z i k| ≤ R) (v : I → K) :
    ∑ j, advance Z v j ^ 2 ≤ R * ∑ i, v i ^ 2 := by
  rw [gramExpansion]
  let f := fun i k => v i ^ 2 * |gramRow Z i k|
  have main : ∑ i, ∑ k, f i k ≤ R * ∑ i, v i ^ 2 := by
    rw [mul_comm, sum_mul]
    refine sum_le_sum fun i _ => ?_
    simp only [f, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  have step : 2 * (∑ i, ∑ k, v i * v k * gramRow Z i k) ≤
      (∑ i, ∑ k, f i k) + ∑ i, ∑ k, f k i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have symm : gramRow Z k i = gramRow Z i k := by simp [gramRow, mul_comm]
    dsimp [f]
    rw [symm]
    have a := mul_nonneg (sq_nonneg (v i - v k)) (sub_nonneg.mpr (neg_le_abs (gramRow Z i k)))
    have b := mul_nonneg (sq_nonneg (v i + v k)) (sub_nonneg.mpr (le_abs_self (gramRow Z i k)))
    linarith only [a,b]
  rw [sum_comm (f := f)] at main
  have alt := main
  rw [sum_comm] at alt
  linarith only [main, alt, step]

private theorem dotSquare (v w : I → K) :
    (∑ j, v j * w j) ^ 2 ≤ (∑ i, v i ^ 2) * ∑ j, w j ^ 2 := by
  have h : 2 * ((∑ j, v j * w j) * ∑ j, v j * w j) ≤
      (∑ i, v i ^ 2) * (∑ j, w j ^ 2) + (∑ i, w i ^ 2) * (∑ j, v j ^ 2) := by
    simp only [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [sq_nonneg (v i * w j - w i * v j)]
  linarith only [h]

theorem fourWalk (Z : I → I → K) (R : K) (hR : 0 ≤ R)
    (hr : ∀ i, ∑ k, |gramRow Z i k| ≤ R) (u w : I → K) :
    (∑ j, advance Z (advance Z u) j * w j) ^ 2 ≤
      R ^ 2 * (∑ i, u i ^ 2) * ∑ j, w j ^ 2 := by
  refine (dotSquare (advance Z (advance Z u)) w).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ => sq_nonneg _)
  rw [sq R, mul_assoc]
  exact (gramEnergy Z R hr _).trans (mul_le_mul_of_nonneg_left (gramEnergy Z R hr u) hR)

/-- A zero rectangle in the support of J+Z has area at most R. -/
theorem gramHole [DecidableEq I] (Z : I → I → K) (R : K)
    (hr : ∀ i, ∑ k, |gramRow Z i k| ≤ R) (S T : Finset I) (hs : S.Nonempty)
    (zero : ∀ i ∈ S, ∀ j ∈ T, Z i j = -1) : (S.card : K) * T.card ≤ R := by
  let v : I → K := fun i => if i ∈ S then 1 else 0
  have vs : ∑ i, v i ^ 2 = (S.card : K) := by
    simp [v, ite_pow]
  have eq (j : I) (hj : j ∈ T) : advance Z v j = -(S.card : K) := by
    simp only [advance, v, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    rw [sum_congr rfl (fun i hi => zero i hi j hj)]
    simp
  have h := (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun j _ _ => sq_nonneg (advance Z v j))).trans (gramEnergy Z R hr v)
  rw [vs, sum_congr rfl (fun j hj => congrArg (fun x => x ^ 2) (eq j hj))] at h
  simp only [sum_const, nsmul_eq_mul, neg_sq] at h
  have hp : (0 : K) < S.card := by exact_mod_cast card_pos.mpr hs
  apply le_of_mul_le_mul_right _ hp
  linarith only [h]

/-- Weighted cut test inspired by VA15 (wcwishson). No common row density required. -/
theorem gramHall [DecidableEq I] (Z : I → I → K) (R : K)
    (hr : ∀ i, ∑ k, |gramRow Z i k| ≤ R) (A : I → Finset I)
    (zero : ∀ i j, j ∉ A i → Z i j = -1)
    (a b : ℕ) (row : ∀ i, a ≤ (A i).card)
    (col : ∀ j, b ≤ (univ.filter fun i => j ∈ A i).card)
    (small : R < (a : K) * b) : ∃ σ : I ≃ I, ∀ i, σ i ∈ A i := by
  suffices hall : ∀ S : Finset I, S.card ≤ (S.biUnion A).card by
    obtain ⟨f, hf, ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ha⟩
  intro S
  by_contra! h
  have hs : S.Nonempty := card_pos.mp (Nat.zero_le _ |>.trans_lt h)
  let T := (S.biUnion A)ᶜ
  have miss (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ T) : j ∉ A i :=
    fun hx => mem_compl.mp hj (mem_biUnion.mpr ⟨i,hi,hx⟩)
  have cut := gramHole Z R hr S T hs fun i hi j hj => zero i j (miss i hi j hj)
  obtain ⟨i,hi⟩ := hs
  have ha := (row i).trans (card_le_card (show A i ⊆ S.biUnion A from
    fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩))
  have ct : T.card = Fintype.card I - (S.biUnion A).card := card_compl _
  have lim := card_le_univ S
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < T.card by omega)
  have hb := (col j).trans (card_le_card
    (show (univ.filter fun i => j ∈ A i) ⊆ Sᶜ from
      fun k hk => mem_compl.mpr fun hks => miss k hks j hj (mem_filter.mp hk).2))
  rw [card_compl] at hb
  have large : (a : K) * b ≤ (S.card : K) * T.card := by
    exact_mod_cast Nat.mul_le_mul (show a ≤ S.card by omega) (show b ≤ T.card by omega)
  exact small.not_ge (large.trans cut)

/-- A diagonal budget and off-diagonal codegree errors suffice. -/
theorem gramBudget (Z : I → I → K) (D e : K) (he : 0 ≤ e)
    (diag : ∀ i, gramRow Z i i ≤ D)
    (codeg : ∀ i j, j ≠ i → |gramRow Z i j| ≤ e) (i : I) :
    ∑ k, |gramRow Z i k| ≤ D + Fintype.card I * e := by
  classical
  have h := sum_le_sum (s := univ.erase i) fun j hj => codeg i j (mem_erase.mp hj).1
  have a : 0 ≤ gramRow Z i i := sum_nonneg fun j _ => mul_self_nonneg _
  have b : (∑ _j ∈ univ.erase i, e) ≤ Fintype.card I * e := by
    simpa using (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
      (f := fun _ : I => e) (fun _ _ _ => he))
  rw [← add_sum_erase _ _ (mem_univ i), abs_of_nonneg a]
  exact add_le_add (diag i) (h.trans b)

/-- Derive the absolute Gram bound directly from normalized row statistics. -/
theorem centeredBudget (B : I → I → K) (D e : K) (he : 0 ≤ e)
    (size : ∀ i j, |B i j - 1| ≤ D)
    (rows : ∀ i, |(∑ k, B i k) - Fintype.card I| ≤ e)
    (codeg : ∀ i j, j ≠ i → |(∑ k, B i k * B j k) - Fintype.card I| ≤ e) (i : I) :
    ∑ j, |gramRow (fun x y => B x y - 1) i j| ≤
      Fintype.card I * D^2 + Fintype.card I * (3*e) := by
  refine gramBudget _ _ _ (by linarith) ?_ ?_ i
  · intro x
    have h := sum_le_sum (s := univ) fun j _ =>
      pow_le_pow_left₀ (abs_nonneg _) (size x j) 2
    simp only [sq_abs] at h
    simpa only [gramRow,sum_const,nsmul_eq_mul,card_univ,sq] using h
  · intro x y hy
    have p := abs_le.mp (codeg x y hy)
    have u := abs_le.mp (rows x)
    have v := abs_le.mp (rows y)
    simp only [gramRow,sub_mul,mul_sub,one_mul,mul_one,sum_sub_distrib,sum_const,
      nsmul_eq_mul,card_univ]
    exact abs_le.mpr (by constructor <;> linarith)

end E743.GL

-- Returns.lean
namespace E743.GL
open Finset
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Loss when the next vertex must avoid a prefix and both endpoints. -/
private theorem lossAt (f : I → K) (U : K) (hU : 0 ≤ U) (S : Finset I) (k : ℕ)
    (bound : S.card ≤ k) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ U) :
    0 ≤ (∑ i, f i) - ∑ i ∈ Sᶜ, f i ∧
    (∑ i, f i) - (∑ i ∈ Sᶜ, f i) ≤ k * U := by
  rw [← sum_add_sum_compl S f,add_sub_cancel_right]
  refine ⟨sum_nonneg fun i _ => (hf i).1, ?_⟩
  have h := sum_le_sum (s := S) fun i _ => (hf i).2
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) hU)

/-- Weighted four-step walks. For distinct endpoints i,j the nested
    complements are exactly the simple returns, with no symmetry factor. -/
theorem trimReturns (i j : I) (w : I → I → I → K) (D : K) (hd : 0 ≤ D)
    (hw : ∀ a b c, 0 ≤ w a b c ∧ w a b c ≤ D) :
    let all := ∑ a, ∑ b, ∑ c, w a b c
    let good := ∑ a ∈ ({i,j} : Finset I)ᶜ, ∑ b ∈ ({i,j,a} : Finset I)ᶜ,
      ∑ c ∈ ({i,j,a,b} : Finset I)ᶜ, w a b c
    0 ≤ all - good ∧ all - good ≤ 9 * (Fintype.card I : K)^2 * D := by
  let M : K := Fintype.card I
  have hm : 0 ≤ M := Nat.cast_nonneg _
  let f := fun a b => ∑ c ∈ ({i,j,a,b} : Finset I)ᶜ, w a b c
  let g := fun a => ∑ b ∈ ({i,j,a} : Finset I)ᶜ, f a b
  have total (v : I → K) (s : Finset I) (H : K) (hp : 0 ≤ H)
      (hv : ∀ x, 0 ≤ v x ∧ v x ≤ H) : 0 ≤ ∑ x ∈ s, v x ∧ ∑ x ∈ s, v x ≤ M * H := by
    refine ⟨sum_nonneg fun x _ => (hv x).1, ?_⟩
    have h := (sum_le_sum (s := s) fun x _ => (hv x).2)
    rw [sum_const,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hp)
  have b2 : ({i,j} : Finset I).card ≤ 2 := by
    have h := card_insert_le i ({j} : Finset I)
    simpa using h
  have b3 (a : I) : ({i,j,a} : Finset I).card ≤ 3 := by
    rw [show ({i,j,a} : Finset I) = insert a {i,j} by ext; simp; tauto]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ b2)
  have b4 (a b : I) : ({i,j,a,b} : Finset I).card ≤ 4 := by
    rw [show ({i,j,a,b} : Finset I) = insert b {i,j,a} by ext; simp; tauto]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (b3 a))
  have hf (a b : I) : 0 ≤ f a b ∧ f a b ≤ M * D := total _ _ _ hd (hw a b)
  have hg (a : I) : 0 ≤ g a ∧ g a ≤ M * (M * D) :=
    total _ _ _ (mul_nonneg hm hd) (hf a)
  have l1 := lossAt g _ (mul_nonneg hm (mul_nonneg hm hd)) _ 2 b2 hg
  have l2 := total (fun a => (∑ b, f a b) - g a) univ (↑(3 : ℕ)* (M*D))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hm hd))
    (fun a => lossAt _ _ (mul_nonneg hm hd) _ 3 (b3 a) (hf a))
  have l3 := total (fun a => ∑ b, ((∑ c, w a b c) - f a b)) univ (M * (↑(4 : ℕ)*D))
    (mul_nonneg hm (mul_nonneg (Nat.cast_nonneg _) hd))
    (fun a => total _ univ _ (mul_nonneg (Nat.cast_nonneg _) hd)
      (fun b => lossAt _ D hd _ 4 (b4 a b) (hw a b)))
  simp only [sum_sub_distrib] at l2 l3
  push_cast at l1 l2 l3
  change 0 ≤ (∑ a, ∑ b, ∑ c, w a b c) - ∑ a ∈ ({i,j} : Finset I)ᶜ, g a ∧
    (∑ a, ∑ b, ∑ c, w a b c) - (∑ a ∈ ({i,j} : Finset I)ᶜ, g a) ≤ 9 * M^2 * D
  constructor <;> linarith only [l1.1,l1.2,l2.1,l2.2,l3.1,l3.2]

end E743.GL

-- Flow.lean
namespace E743.GL
open Finset
variable {K I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype I]

/-- The signed drift for any row statistic. d is the normalized count
    of simple return paths, x is the weight at the current column. -/
theorem flowDrift (B d w : I → K) (x M e r : K)
    (hx : |x| ≤ 1) (hb : ∀ i, 0 ≤ B i) (hd : ∀ i, |d i - 1| ≤ e)
    (hw : ∀ i, |w i - x| ≤ 1) (hs : |(∑ i, B i) - M| ≤ r) :
    |(∑ i, B i * d i * (w i - x)) - ((∑ i, B i * w i) - M * x)| ≤
      e * (∑ i, B i) + r := by
  let E := fun i => B i * (d i - 1) * (w i - x)
  have one (i : I) : |E i| ≤ e * B i := by
    simp only [E,abs_mul,abs_of_nonneg (hb i)]
    rw [mul_comm e]
    exact (mul_le_of_le_one_right
      (mul_nonneg (hb i) (abs_nonneg _)) (hw i)).trans
      (mul_le_mul_of_nonneg_left (hd i) (hb i))
  have eq : (∑ i, B i * d i * (w i - x)) - ((∑ i, B i * w i) - M * x) =
      (∑ i, E i) - ((∑ i, B i)-M)*x := by
    simp only [E,mul_sub,sub_mul,mul_one,sum_sub_distrib,sum_mul]
    ring1
  rw [eq,sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => one i)
  · rw [abs_neg,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans hs

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Flux balance for a test function under a symmetric transition. -/
theorem stationaryFlow (W : I → I → K) (sym : ∀ i j, W i j = W j i) (f : I → K) :
    ∑ i, ∑ j, W i j * (f j - f i) = 0 := by
  simp only [mul_sub,sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym]

/-- Average gain is near B, loss near M when the entry is occupied.
    This bounds the frequency even for B = 0, without dividing by B. -/
theorem cellFrequency (gain loss z : I → K) (B M e : K)
    (g : ∀ i, |gain i - B| ≤ e * B)
    (l : ∀ i, |loss i - M*z i| ≤ e * (M*z i))
    (balance : ∑ i, (gain i - loss i) = 0) :
    |(Fintype.card I : K) * B - M * (∑ i, z i)| ≤
      e * ((Fintype.card I : K) * B + M * ∑ i, z i) := by
  have bound (i : I) : |(loss i - M*z i) - (gain i - B)| ≤ e * (M*z i) + e * B :=
    (abs_sub _ _).trans (add_le_add (l i) (g i))
  have hh := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => bound i)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hh
  rw [sum_sub_distrib,sub_eq_zero] at balance
  rw [balance] at hh
  rw [show (∑ i, loss i) - M * (∑ i, z i) - ((∑ i, loss i) - (Fintype.card I : K) * B) =
      (Fintype.card I : K) * B - M * (∑ i, z i) by ring1] at hh
  exact hh.trans (le_of_eq (by ring1))

end E743.GL

-- Moments.lean
namespace E743.GL
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem secant (x y L : K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 ≤ L)
    (h : x - y ≤ L) (k : ℕ) :
    x^(k+1) - y^(k+1) ≤ ((k:K)+1) * L * x^k := by
  by_cases hxy : x ≤ y
  · exact (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy _)).trans
      (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hl)
        (pow_nonneg hx _))
  have yx := le_of_not_ge hxy
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have u := mul_le_mul_of_nonneg_right h (pow_nonneg hy (k+1))
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy yx (k+1)) hl
    have w := mul_le_mul_of_nonneg_right ih hx
    rw [Nat.cast_succ]
    simp only [pow_succ] at u v w ⊢
    linarith only [u,v,w]

private theorem pairedCost (x y t L : K) (hl : 0 ≤ L) (h : |x-y| ≤ L) (k : ℕ) :
    (x-y) * (max (x-t) 0 ^ (k+1) - max (y-t) 0 ^ (k+1)) ≤
      ((k:K)+1)*L^2 * (max (x-t) 0 ^ k + max (y-t) 0 ^ k) := by
  have aux (a b : K) (hab : b ≤ a) (hd : a-b ≤ L) :
      (a-b) * (max (a-t) 0 ^ (k+1) - max (b-t) 0 ^ (k+1)) ≤
      ((k:K)+1)*L^2 * (max (a-t) 0 ^ k + max (b-t) 0 ^ k) := by
    have ha := le_max_right (a-t) (0:K)
    have hb := le_max_right (b-t) (0:K)
    have he : max (a-t) 0 - max (b-t) 0 ≤ L := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith only [hd,le_max_left (b-t) (0:K)]) (add_nonneg hl hb)
    have h0 : 0 ≤ (k:K)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    have i := mul_le_mul_of_nonneg_left (secant _ _ L ha hb hl he k) (sub_nonneg.mpr hab)
    have j := mul_le_mul_of_nonneg_right hd
      (mul_nonneg (mul_nonneg h0 hl) (pow_nonneg ha k))
    have m := mul_nonneg (mul_nonneg h0 (sq_nonneg L)) (pow_nonneg hb k)
    linarith only [i,j,m]
  rcases le_total y x with l|l
  · exact aux x y l (abs_le.mp h).2
  · have e := aux y x l (by linarith only [(abs_le.mp h).1])
    linarith only [e]

/-- Symmetric finite weights, no normalization required.
    The drift only needs a lower bound above the offset t. -/
theorem exchangeMoment {I : Type*} [Fintype I] (W : I → I → K) (f : I → K)
    (a t L : K) (hl : 0 ≤ L) (hw : ∀ i j, 0 ≤ W i j)
    (sym : ∀ i j, W i j = W j i)
    (jump : ∀ i j, W i j ≠ 0 → |f i - f j| ≤ L)
    (drift : ∀ i, t < f i → a * (f i - t) * (∑ j, W i j) ≤
      ∑ j, W i j * (f i - f j)) (k : ℕ) :
    a * (∑ i, (∑ j, W i j) * max (f i - t) 0 ^ (k+2)) ≤
    ((k:K)+1)*L^2 * ∑ i, (∑ j, W i j) * max (f i - t) 0 ^ k := by
  let z := fun i => max (f i - t) 0
  let g := fun i j => W i j * (f i - f j) * z i ^ (k+1)
  let h := fun i j => W i j * z i ^ k
  let C := ((k:K)+1)*L^2
  have first : a * (∑ i, (∑ j, W i j) * z i ^ (k+2)) ≤ ∑ i, ∑ j, g i j := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    dsimp only [g]
    rw [← sum_mul]
    rcases lt_or_ge t (f i) with hi|hi
    · have e := mul_le_mul_of_nonneg_right (drift i hi)
        (pow_nonneg (le_max_right (f i - t) (0:K)) (k+1))
      dsimp only [z]
      rw [max_eq_left (sub_nonneg.mpr hi.le)] at e ⊢
      rw [pow_succ _ (k+1)]
      linarith only [e]
    · simp [z,max_eq_right (sub_nonpos.mpr hi)]
  have second : (∑ i, ∑ j, (g i j + g j i)) ≤ C * ∑ i, ∑ j, (h i j + h j i) := by
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    dsimp only [g,h,z,C]
    rw [sym j i]
    by_cases he : W i j = 0
    · simp [he]
    linarith only [mul_le_mul_of_nonneg_left
      (pairedCost (f i) (f j) t L hl (jump i j he) k) (hw i j)]
  simp only [sum_add_distrib] at second
  rw [sum_comm (f := g),sum_comm (f := h)] at second
  have finish : (∑ i, ∑ j, g i j) ≤ C * ∑ i, ∑ j, h i j := by
    rw [sum_comm (f := g), sum_comm (f := h)]
    linarith only [second]
  apply first.trans
  simpa only [h, sum_mul, C, z] using finish


theorem exchangeTail {I : Type*} [Fintype I] (W : I → I → K) (f : I → K)
    (a t L : K) (ha : 0 < a) (hl : 0 ≤ L) (hw : ∀ i j, 0 ≤ W i j)
    (sym : ∀ i j, W i j = W j i)
    (jump : ∀ i j, W i j ≠ 0 → |f i - f j| ≤ L)
    (drift : ∀ i, t < f i → a * (f i - t) * (∑ j, W i j) ≤
      ∑ j, W i j * (f i - f j)) (m : ℕ) (B U : K) (hB : 0 ≤ B)
    (hU : 0 ≤ U) (size : (2 * (m:K) + 1) * L^2 ≤ a * B) :
    (∑ i ∈ univ.filter (fun i => t + U ≤ f i), ∑ j, W i j) * U^(2*m) ≤
      B^m * ∑ i, ∑ j, W i j := by
  let mass := fun i => ∑ j, W i j
  let z := fun i => max (f i - t) 0
  have hm (i : I) : 0 ≤ mass i := sum_nonneg fun j _ => hw i j
  have hz (i : I) (k : ℕ) : 0 ≤ mass i * z i ^ k :=
    mul_nonneg (hm i) (pow_nonneg (le_max_right _ _) _)
  have bound (k : ℕ) (hk : k ≤ m) :
      (∑ i, mass i * z i ^ (2*k)) ≤ B^k * ∑ i, mass i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ m := by omega
      have p : ((↑(2*k) : K)+1)*L^2 ≤ a*B := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg L)) size
        have t' : (↑(2*k) : K) ≤ ↑(2*m) := by exact_mod_cast Nat.mul_le_mul_left 2 hk'
        push_cast at t' ⊢
        exact add_le_add t' le_rfl
      apply le_of_mul_le_mul_left _ ha
      rw [Nat.mul_succ]
      refine (exchangeMoment W f a t L hl hw sym jump drift (2*k)).trans ?_
      have g := mul_le_mul_of_nonneg_right p (sum_nonneg (s := univ) (fun i _ => hz i (2*k)))
      refine g.trans ?_
      rw [pow_succ', mul_assoc a, mul_assoc (B) (B^k)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih hk') hB) ha.le
  refine le_trans ?_ (bound m le_rfl)
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => t + U ≤ f i) univ)
    (fun i _ _ => hz i (2*m)))
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU ?_ _) (hm i)
  exact (le_sub_iff_add_le'.mpr (mem_filter.mp hi).2).trans (le_max_left _ _)

end E743.GL

-- Five.lean
namespace E743.GL.Five
open Finset Equiv
open scoped Classical
noncomputable section
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev Q (I : Type) := I × I × I × I × I

def ok : Q I → Prop
  | (i,j,a,b,c) => i ≠ j ∧ a ∉ ({i,j} : Finset I) ∧ b ∉ ({i,j,a} : Finset I) ∧
      c ∉ ({i,j,a,b} : Finset I)

def flip : Perm (Q I) where
  toFun t := (t.1,t.2.2.2.2,t.2.2.2.1,t.2.2.1,t.2.1)
  invFun t := (t.1,t.2.2.2.2,t.2.2.2.1,t.2.2.1,t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def turn : Perm (Q I) where
  toFun t := (t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2,t.1)
  invFun t := (t.2.2.2.2,t.1,t.2.1,t.2.2.1,t.2.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem okFlip (t : Q I) : ok (flip t) ↔ ok t := by
  obtain ⟨i,j,a,b,c⟩ := t
  change ok (i,c,b,a,j) ↔ _
  simp [ok,eq_comm,and_assoc,and_left_comm,and_comm]

theorem okTurn (t : Q I) : ok (turn t) ↔ ok t := by
  obtain ⟨i,j,a,b,c⟩ := t
  change ok (j,a,b,c,i) ↔ _
  simp [ok,eq_comm,and_assoc,and_left_comm,and_comm]

def rot : Q I → Perm I
  | (i,j,a,b,c) => (((swap i j).trans (swap i a)).trans (swap i b)).trans (swap i c)

theorem reverse (t : Q I) (s u : Perm I) :
    (rot t).trans s = u ↔ (rot (flip t)).trans u = s := by
  obtain ⟨i,j,a,b,c⟩ := t
  change (rot (i,j,a,b,c)).trans s = u ↔ (rot (i,c,b,a,j)).trans u = s
  constructor
  · rintro rfl
    ext x
    simp [rot]
  · rintro rfl
    ext x
    simp [rot]

theorem onRows (i j a b c : I) (h : ok (i,j,a,b,c)) :
    let r := rot (i,j,a,b,c)
    r i = j ∧ r j = a ∧ r a = b ∧ r b = c ∧ r c = i := by
  simp only [ok,mem_insert,mem_singleton,not_or] at h
  obtain ⟨ij,⟨ai,aj⟩,⟨bi,bj,ba⟩,ci,cj,ca,cb⟩ := h
  simp [rot,swap_apply_def,ij.symm,ai,aj,Ne.symm aj,bi,bj,Ne.symm bj,
    ba,Ne.symm ba,ci,cj,Ne.symm cj,ca,Ne.symm ca,cb,Ne.symm cb]

theorem offRows (i j a b c x : I) (h : x ∉ ({i,j,a,b,c} : Finset I)) :
    rot (i,j,a,b,c) x = x := by
  simp at h
  simp [rot,swap_apply_def,h]

variable [Fintype I]

def score (w : I → I → K) (s : Perm I) := ∑ x, w x (s x)
def inc (w : I → I → K) (s : Perm I) (i j : I) := w i (s j) - w i (s i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem fiveChange (w : I → I → K) (s : Perm I) (i j a b c : I) (h : ok (i,j,a,b,c)) :
    score w ((rot (i,j,a,b,c)).trans s) - score w s =
      inc w s i j + inc w s j a + inc w s a b + inc w s b c + inc w s c i := by
  obtain ⟨r1,r2,r3,r4,r5⟩ := onRows i j a b c h
  unfold score
  rw [← sum_sub_distrib, ← sum_subset (subset_univ ({i,j,a,b,c} : Finset I))
    (fun x _ hx => by simp only [trans_apply,offRows i j a b c x hx,sub_self])]
  simp only [ok,mem_insert,mem_singleton,not_or] at h
  obtain ⟨ij,⟨ai,aj⟩,⟨bi,bj,ba⟩,ci,cj,ca,cb⟩ := h
  simp [sum_insert,ij,Ne.symm ai,Ne.symm aj,Ne.symm bi,Ne.symm bj,Ne.symm ba,Ne.symm ci,Ne.symm cj,Ne.symm ca,
    Ne.symm cb,r1,r2,r3,r4,r5,inc,add_assoc]
  ring1

def props (I : Type) [Fintype I] [DecidableEq I] := univ.filter (@ok I _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem expandProps (g : Q I → K) :
    (∑ t ∈ props I, g t) = ∑ i, ∑ j, if i = j then 0 else
      ∑ a ∈ ({i,j} : Finset I)ᶜ, ∑ b ∈ ({i,j,a} : Finset I)ᶜ,
        ∑ c ∈ ({i,j,a,b} : Finset I)ᶜ, g (i,j,a,b,c) := by
  have aux (s : Finset I) (f : I → K) : ∑ a ∈ sᶜ, f a = ∑ a, if a ∈ s then 0 else f a := by
    have eq : sᶜ = univ.filter (fun x => x ∉ s) := by ext; simp
    rw [eq,sum_filter]
    simp only [ite_not]
  simp only [props,sum_filter,Fintype.sum_prod_type,ok,aux]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases ij : i = j
  · simp [ij]
  simp only [ij, ↓reduceIte,ne_eq,not_false_eq_true,true_and]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ ({i,j} : Finset I)
  · simp only [ha,not_true_eq_false,false_and,↓reduceIte,sum_const_zero]
  simp only [ha,not_false_eq_true,true_and,↓reduceIte]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ ({i,j,a} : Finset I)
  · simp only [hb,not_true_eq_false,false_and,↓reduceIte,sum_const_zero]
  simp only [hb,not_false_eq_true,true_and,↓reduceIte,ite_not]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem turnSum (g : Q I → K) : (∑ t ∈ props I, g (turn t)) = ∑ t ∈ props I, g t := by
  unfold props
  rw [sum_filter,sum_filter]
  exact Fintype.sum_equiv turn _ _ fun t => by simp only [okTurn]

def rate (r : I → K) : Q I → K
  | (i,j,a,b,c) => r i * r j * r a * r b * r c

def prodC (C : I → I → K) : Q I → K
  | (i,j,a,b,c) => C i j * C j a * C a b * C b c * C c i

def Legal (P : I → I → Prop) (s : Perm I) : Prop := ∀ i, P i (s i)
abbrev State (P : I → I → Prop) := {s : Perm I // Legal P s}

def entry (P : I → I → Prop) (r : I → K) (s : Perm I) (i j : I) :=
  if P i (s j) then r i else 0

def accept {P : I → I → Prop} (r : I → K) (s : State P) (t : Q I) :=
  if Legal P ((rot t).trans s.val) then rate r t else 0

variable {P : I → I → Prop}

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype I] in
theorem acceptEq (r : I → K) (s : State P) (t : Q I) (ht : ok t) :
    accept r s t = prodC (entry P r s.val) t := by
  obtain ⟨i,j,a,b,c⟩ := t
  obtain ⟨r1,r2,r3,r4,r5⟩ := onRows i j a b c ht
  have iff : Legal P ((rot (i,j,a,b,c)).trans s.val) ↔
      P i (s.val j) ∧ P j (s.val a) ∧ P a (s.val b) ∧ P b (s.val c) ∧ P c (s.val i) := by
    constructor
    · intro h
      simpa only [trans_apply,r1,r2,r3,r4,r5] using
        And.intro (h i) (And.intro (h j) (And.intro (h a) (And.intro (h b) (h c))))
    · rintro ⟨hi,hj,ha,hb,hc⟩ x
      by_cases hx : x ∈ ({i,j,a,b,c} : Finset I)
      · simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp_all only [trans_apply]
      · simpa only [trans_apply,offRows _ _ _ _ _ _ hx] using s.property x
  have pair (p q : Prop) [Decidable p] [Decidable q] (x y : K) :
      (if p then x else 0) * (if q then y else 0) = (if p ∧ q then x*y else 0) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
  simp only [accept,iff,prodC,entry,rate,pair,and_assoc]

instance stateFintype : Fintype (State P) :=
  Fintype.ofInjective (fun s : State P => (s.val : I → I))
    (fun _ _ h => Subtype.ext (Perm.ext (congrFun h)))

def part (r : I → K) (s u : State P) (t : Q I) :=
  if (rot t).trans s.val = u.val then rate r t else 0

def jump (r : I → K) (s u : State P) := ∑ t ∈ props I, part r s u t

def W (r : I → K) (s u : State P) :=
  (jump r s u + if s = u then ((props I).card : K) - ∑ v : State P, jump r s v else 0) /
    (props I).card

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem partReverse (r : I → K) (s u : State P) (t : Q I) :
    part r s u t = part r u s (flip t) := by
  have h : rate r (flip t) = rate r t := by
    obtain ⟨i,j,a,b,c⟩ := t
    change rate r (i,c,b,a,j) = _
    simp only [rate]
    ring1
  unfold part
  simp only [reverse t s.val u.val,h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem reversible (r : I → K) (s u : State P) : W r s u = W r u s := by
  by_cases he : s = u
  · rw [he]
  simp only [W,he,Ne.symm he,↓reduceIte,add_zero]
  unfold jump props
  rw [sum_filter,sum_filter]
  congr 1
  exact Fintype.sum_equiv flip _ _ fun t => by simp only [okFlip,partReverse r s u t]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem evaluatePart (r : I → K) (s : State P) (t : Q I) (f : Perm I → K) :
    (∑ u : State P, part r s u t * f u.val) =
      accept r s t * f ((rot t).trans s.val) := by
  let v := (rot t).trans s.val
  by_cases h : Legal P v
  · rw [sum_eq_single (⟨v,h⟩ : State P)]
    · simp only [part,accept,if_pos h,v,↓reduceIte]
    · intro u _ hu
      have ne : v ≠ u.val := fun e => hu (Subtype.ext e.symm)
      rw [part,if_neg ne,zero_mul]
    · simp
  · rw [accept,if_neg h,zero_mul]
    apply sum_eq_zero
    intro u _
    have ne : v ≠ u.val := fun e => h (e.symm ▸ u.property)
    rw [part,if_neg ne,zero_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem evalJump (r : I → K) (s : State P) (f : Perm I → K) :
    (∑ u : State P, jump r s u * f u.val) =
      ∑ t ∈ props I, accept r s t * f ((rot t).trans s.val) := by
  simp only [jump,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => evaluatePart _ _ _ _

theorem transitionNonneg (r : I → K) (hr : ∀ x, 0 ≤ r x ∧ r x ≤ 1) (s u : State P) :
    0 ≤ W r s u := by
  have pair {a b : K} (x : 0 ≤ a ∧ a ≤ 1) (y : 0 ≤ b ∧ b ≤ 1) :
      0 ≤ a*b ∧ a*b ≤ 1 :=
    ⟨mul_nonneg x.1 y.1,(mul_le_of_le_one_right x.1 y.2).trans x.2⟩
  have bound (t : Q I) : 0 ≤ rate r t ∧ rate r t ≤ 1 := by
    obtain ⟨i,j,a,b,c⟩ := t
    exact pair (pair (pair (pair (hr i) (hr j)) (hr a)) (hr b)) (hr c)
  have mass := evalJump r s (fun _ => 1)
  simp only [mul_one] at mass
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply add_nonneg
  · exact sum_nonneg fun t _ => by unfold part; split; exact (bound t).1; exact le_rfl
  split
  · apply sub_nonneg.mpr
    rw [mass]
    have b : (∑ t ∈ props I, accept r s t) ≤ ∑ _t ∈ props I, (1 : K) :=
      sum_le_sum fun t _ => by unfold accept; split; exact (bound t).2; exact zero_le_one
    simpa using b
  · exact le_rfl

theorem rowOne (r : I → K) (s : State P) (hn : (props I).Nonempty) :
    ∑ u : State P, W r s u = 1 := by
  simp only [W,div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,add_sub_cancel]
  have hp : (0 : K) < (props I).card := Nat.cast_pos.mpr (card_pos.mpr hn)
  simpa [div_eq_mul_inv] using div_self hp.ne'

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem expected (r : I → K) (s : State P) (f : Perm I → K) :
    (∑ u : State P, W r s u * (f u.val - f s.val)) =
    (∑ t ∈ props I, prodC (entry P r s.val) t *
      (f ((rot t).trans s.val) - f s.val)) / (props I).card := by
  have eq (u : State P) : W r s u * (f u.val - f s.val) =
      jump r s u * (f u.val - f s.val) / (props I).card := by
    by_cases h : s = u
    · simp [h]
    · simp [W,h,div_mul_eq_mul_div]
  simp only [eq,div_eq_mul_inv,← sum_mul]
  rw [evalJump r s (fun v => f v - f s.val)]
  congr 1
  exact sum_congr rfl fun t ht => by rw [acceptEq _ _ _ (mem_filter.mp ht).2]

def first (D : I → I → K) (t : Q I) := D t.1 t.2.1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem marked (C D : I → I → K) :
    (∑ t ∈ props I, prodC C t * (first D t + first D (turn t) +
      first D (turn (turn t)) + first D (turn (turn (turn t))) +
      first D (turn (turn (turn (turn t)))))) =
    5 * ∑ t ∈ props I, prodC C t * first D t := by
  have step (g : Q I → K) : (∑ t ∈ props I, prodC C t * g (turn t)) =
      ∑ t ∈ props I, prodC C t * g t := by
    rw [← turnSum (fun t => prodC C t * g t)]
    refine sum_congr rfl fun t _ => ?_
    obtain ⟨i,j,a,b,c⟩ := t
    have hp : prodC C (turn (i,j,a,b,c)) = prodC C (i,j,a,b,c) := by
      change prodC C (j,a,b,c,i) = _
      simp only [prodC]
      ring1
    rw [hp]
  simp only [mul_add,sum_add_distrib]
  rw [step (fun t => first D (turn (turn (turn t)))),step (fun t => first D (turn (turn t))),
    step (fun t => first D (turn t)),step (first D)]
  ring1

def back (C : I → I → K) (i j : I) :=
  ∑ a ∈ ({i,j} : Finset I)ᶜ, ∑ b ∈ ({i,j,a} : Finset I)ᶜ,
    ∑ c ∈ ({i,j,a,b} : Finset I)ᶜ, C j a * C a b * C b c * C c i

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem markedBack (C D : I → I → K) (hd : ∀ i, D i i = 0) :
    (∑ t ∈ props I, prodC C t * first D t) =
    ∑ i, ∑ j, C i j * back C i j * D i j := by
  rw [expandProps]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h,hd]
  rw [if_neg h]
  simp only [back,mul_sum,sum_mul,prodC,first,mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem markedDrift (r : I → K) (s : State P) (w : I → I → K) :
    let C := entry P r s.val
    (∑ u : State P, W r s u * (score w u.val - score w s.val)) =
      (5 * ∑ i, ∑ j, C i j * back C i j * inc w s.val i j) / (props I).card := by
  dsimp only
  rw [expected, ← markedBack _ _ (fun i => sub_self _), ← marked]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨i,j,a,b,c⟩ := t
  rw [fiveChange _ _ _ _ _ _ _ (mem_filter.mp ht).2]
  rfl

theorem countProps (I : Type) [Fintype I] [DecidableEq I] :
    let M := Fintype.card I
    (props I).card = M*(M-1)*(M-2)*(M-3)*(M-4) := by
  let M := Fintype.card I
  let D : ℚ := (↑(M-2) : ℚ) * ↑(M-3) * ↑(M-4)
  have hx (i j : I) (ij : i ≠ j) :
      (∑ a ∈ ({i,j} : Finset I)ᶜ, ∑ b ∈ ({i,j,a} : Finset I)ᶜ,
        ∑ _c ∈ ({i,j,a,b} : Finset I)ᶜ, (1 : ℚ)) = D := by
    have eq (a : I) (ha : a ∈ ({i,j} : Finset I)ᶜ) :
        (∑ b ∈ ({i,j,a} : Finset I)ᶜ, ∑ _c ∈ ({i,j,a,b} : Finset I)ᶜ, (1 : ℚ)) =
          (↑(M-3) : ℚ) * ↑(M-4) := by
      simp at ha
      have e (b : I) (hb : b ∈ ({i,j,a} : Finset I)ᶜ) :
          (∑ _c ∈ ({i,j,a,b} : Finset I)ᶜ, (1 : ℚ)) = ↑(M-4) := by
        simp at hb
        simp [card_compl,ij,M,Ne.symm ha.1,Ne.symm ha.2,Ne.symm hb.1,Ne.symm hb.2.1,
          Ne.symm hb.2.2]
        omega
      rw [sum_congr rfl e]
      simp [card_compl,M,ij,Ne.symm ha.1,Ne.symm ha.2]
      omega
    rw [sum_congr rfl eq]
    simp [card_compl,M,D,ij,mul_assoc]
    omega
  have line (i : I) : (∑ j, if i = j then (0 : ℚ) else ∑ a ∈ ({i,j} : Finset I)ᶜ,
      ∑ b ∈ ({i,j,a} : Finset I)ᶜ, ∑ _c ∈ ({i,j,a,b} : Finset I)ᶜ, (1 : ℚ)) = ↑(M-1) * D := by
    have eq (j : I) (_ : j ∈ univ) : (if i = j then (0 : ℚ) else
        ∑ a ∈ ({i,j} : Finset I)ᶜ, ∑ b ∈ ({i,j,a} : Finset I)ᶜ,
          ∑ _c ∈ ({i,j,a,b} : Finset I)ᶜ, (1 : ℚ)) = if j ∈ ({i} : Finset I)ᶜ then D else 0 := by
      by_cases h : i = j
      · simp [h]
      · rw [if_neg h,if_pos (mem_compl.mpr (by simpa using Ne.symm h)),hx i j h]
    rw [sum_congr rfl eq,sum_ite_mem]
    simp [M,card_compl]
  have e := expandProps (fun _ : Q I => (1 : ℚ))
  have e2 := sum_congr (show (univ : Finset I) = univ from rfl) (fun i _ => line i)
  rw [e2] at e
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,D,M,← mul_assoc] at e
  dsimp only
  exact_mod_cast e

theorem enough (large : 5 ≤ Fintype.card I) : (props I).Nonempty := by
  apply card_pos.mp
  rw [countProps]
  repeat' first | apply Nat.mul_pos | omega

theorem stepBound (r : I → K) (s u : State P) (h : W r s u ≠ 0)
    (w : I → I → K) (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) :
    |score w s.val - score w u.val| ≤ 5 := by
  by_cases eq : s = u
  · simp [eq]
  have ex : ∃ t ∈ props I, (rot t).trans s.val = u.val := by
    by_contra! hn
    have z : jump r s u = 0 := sum_eq_zero fun t ht => if_neg (hn t ht)
    exact h (by simp [W,z,eq])
  obtain ⟨⟨i,j,a,b,c⟩,ht,e⟩ := ex
  rw [abs_sub_comm,← e,fiveChange w _ _ _ _ _ _ (mem_filter.mp ht).2]
  have bd (x y : I) : |inc w s.val x y| ≤ 1 := by
    have h1 := hw x (s.val x)
    have h2 := hw x (s.val y)
    unfold inc
    rw [abs_le]
    constructor <;> linarith
  have add {x y v : K} (a1 : |x| ≤ v) (a2 : |y| ≤ 1) : |x+y| ≤ v+1 :=
    (abs_add_le _ _).trans (add_le_add a1 a2)
  exact (add (add (add (add (bd i j) (bd j a)) (bd a b)) (bd b c)) (bd c i)).trans (by norm_num)

end
end E743.GL.Five

-- Estimate.lean
namespace E743.GL.Five
open Finset Equiv
open scoped Classical
noncomputable section
variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P : I → I → Prop}

def normBack (C : I → I → K) (i j : I) : K :=
  if i = j then 1 else back C i j / (Fintype.card I : K)^3

def beta (I : Type) [DecidableEq I] [Fintype I] (p : K) : K :=
  5 * p^5 * (Fintype.card I : K)^3 / (props I).card

def flux (C w : I → I → K) (s : Perm I) :=
  ∑ i, ∑ j, C i j * normBack C i j * inc w s i j

theorem betaPos (p : K) (hp : 0 < p) (large : 5 ≤ Fintype.card I) : 0 < beta I p := by
  have hm : (0 : K) < Fintype.card I := Nat.cast_pos.mpr (by omega)
  exact div_pos (mul_pos (mul_pos (by norm_num) (pow_pos hp _)) (pow_pos hm _))
    (Nat.cast_pos.mpr (card_pos.mpr (enough large)))

theorem normalizedDrift (large : 5 ≤ Fintype.card I) (p : K) (b : I → K)
    (s : State P) (w : I → I → K) :
    (∑ u : State P, W (fun x => p*b x) s u * (score w u.val - score w s.val)) =
      beta I p * flux (entry P b s.val) w s.val := by
  let C := entry P b s.val
  have sc (i j : I) : entry P (fun x => p*b x) s.val i j = p*C i j := by
    simp only [C,entry]; split <;> simp
  have q (i j : I) :
      back (entry P (fun x => p*b x) s.val) i j = p^4 * back C i j := by
    simp only [back,sc,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b' _ => sum_congr rfl fun c _ => ?_
    ring1
  have hm : (0 : K) < Fintype.card I := Nat.cast_pos.mpr (by omega)
  have eq (i j : I) : entry P (fun x => p*b x) s.val i j *
      back (entry P (fun x => p*b x) s.val) i j * inc w s.val i j =
      (p^5 * (Fintype.card I : K)^3) * (C i j * normBack C i j * inc w s.val i j) := by
    by_cases h : i = j
    · simp [h,inc]
    rw [sc,q,normBack,if_neg h]
    have key : (Fintype.card I : K)^3 * (back C i j / (Fintype.card I : K)^3) = back C i j :=
      mul_div_cancel₀ _ (pow_pos hm 3).ne'
    calc
      _ = p^5 * C i j * back C i j * inc w s.val i j := by ring1
      _ = p^5 * C i j * ((Fintype.card I : K)^3 *
          (back C i j / (Fintype.card I : K)^3)) * inc w s.val i j := by rw [key]
      _ = _ := by ring1
  rw [markedDrift]
  simp only [eq,← mul_sum]
  unfold beta flux
  dsimp only [C]
  ring1

def walks (C : I → I → K) (i j : I) :=
  ∑ a, ∑ b, ∑ c, C j a * C a b * C b c * C c i

theorem returnError (C : I → I → K) (D e : K) (hd : 0 ≤ D) (he : 0 ≤ e)
    (hc : ∀ x y, 0 ≤ C x y ∧ C x y ≤ D)
    (h : ∀ i j, i ≠ j → |walks C i j - (Fintype.card I : K)^3| ≤ e)
    (i j : I) :
    |normBack C i j - 1| ≤ (e + 9 * (Fintype.card I : K)^2 * D^4) /
      (Fintype.card I : K)^3 := by
  have m : (0 : K) < Fintype.card I := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have m3 := pow_pos m 3
  by_cases hij : i = j
  · rw [normBack,if_pos hij,sub_self,abs_zero]
    exact div_nonneg (add_nonneg he (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (pow_nonneg hd _))) m3.le
  have mul {x y X Y : K} (a : 0 ≤ x ∧ x ≤ X) (b : 0 ≤ y ∧ y ≤ Y) :
      0 ≤ x*y ∧ x*y ≤ X*Y :=
    ⟨mul_nonneg a.1 b.1,mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)⟩
  have t : 0 ≤ walks C i j - back C i j ∧
      walks C i j - back C i j ≤ 9*(Fintype.card I : K)^2*D^4 := by
    apply trimReturns i j (fun a b c => C j a * C a b * C b c * C c i) (D^4)
      (pow_nonneg hd _)
    intro a b c
    rw [show D^4 = D*D*D*D by ring1]
    exact mul (mul (mul (hc j a) (hc a b)) (hc b c)) (hc c i)
  rw [normBack,if_neg hij,div_sub_one m3.ne',div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr m3),← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ m3.le
  have q := abs_le.mp (h i j hij)
  rw [abs_le]
  constructor <;> linarith only [q.1,q.2,t.1,t.2]

def centerSum (P : I → I → Prop) (b : I → K) (w : I → I → K) :=
  ∑ i, ∑ j, (if P i j then b i else 0) * w i j

theorem driftBound (b : I → K) (w : I → I → K) (s : State P)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) (hb : ∀ i, 0 ≤ b i)
    (e r : K) (he : 0 ≤ e)
    (rows : ∀ i, |(∑ j, if P i j then b i else 0) - (Fintype.card I : K)| ≤ r)
    (ret : ∀ i j, |normBack (entry P b s.val) i j - 1| ≤ e) :
    let M : K := Fintype.card I
    |flux (entry P b s.val) w s.val - (centerSum P b w - M * score w s.val)| ≤
      M * (e * (M+r) + r) := by
  let M : K := Fintype.card I
  let C := entry P b s.val
  have ck (i : I) : |(∑ j, C i j) - M| ≤ r := by
    rw [show (∑ j, C i j) = (∑ j, if P i j then b i else 0) from
      Equiv.sum_comp s.val (fun j => if P i j then b i else 0)]
    exact rows i
  have point (i : I) :
      |(∑ j, C i j * normBack C i j * inc w s.val i j) -
        ((∑ j, (if P i j then b i else 0) * w i j) - M * w i (s.val i))| ≤
        e * (M+r) + r := by
    rw [← Equiv.sum_comp s.val (fun j => (if P i j then b i else 0) * w i j)]
    have cc (j : I) : 0 ≤ C i j := by unfold C entry; split; exact hb _; exact le_rfl
    have bound := flowDrift (C i) (normBack C i) (fun j => w i (s.val j))
      (w i (s.val i)) M e r (by rw [abs_of_nonneg (hw _ _).1]; exact (hw _ _).2)
      cc (ret i) (fun j => by
        rw [abs_le]
        have a := hw i (s.val i)
        have z := hw i (s.val j)
        constructor <;> linarith) (ck i)
    exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left
      (show (∑ j, C i j) ≤ M+r by linarith [(abs_le.mp (ck i)).2]) he) le_rfl)
  have u := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (s := univ) fun i _ => point i)
  simp only [sum_const,nsmul_eq_mul,card_univ,sum_sub_distrib,← mul_sum] at u
  exact u

/-- Concrete upper tail. The only combinatorial estimates required are the row sums
    and simple-return estimates, uniformly on the allowed permutations. -/
theorem fiveTail (large : 5 ≤ Fintype.card I) (p : K) (hp : 0 < p)
    (b : I → K) (hb : ∀ i, 0 ≤ b i) (cap : ∀ i, p*b i ≤ 1)
    (w : I → I → K) (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1)
    (e r : K) (he : 0 ≤ e)
    (rows : ∀ i, |(∑ j, if P i j then b i else 0) - (Fintype.card I : K)| ≤ r)
    (ret : ∀ (s : State P) i j, |normBack (entry P b s.val) i j - 1| ≤ e)
    (T B U : K) (m : ℕ) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (ht : centerSum P b w + (Fintype.card I : K) *
      (e * ((Fintype.card I : K)+r) + r) ≤ (Fintype.card I : K)*T)
    (size : (2*(m : K)+1)*5^2 ≤ (beta I p * Fintype.card I) * B) :
    ((univ.filter (fun s : State P => T+U ≤ score w s.val)).card : K) * U^(2*m) ≤
      B^m * (Fintype.card (State P) : K) := by
  let R := fun i => p*b i
  let F := fun s : State P => score w s.val
  let M : K := Fintype.card I
  have a := betaPos p hp large
  have ha := mul_pos a (show 0 < M from Nat.cast_pos.mpr (by omega))
  have hr (i : I) : 0 ≤ R i ∧ R i ≤ 1 := ⟨mul_nonneg hp.le (hb i),cap i⟩
  have row (s : State P) := rowOne R s (enough large)
  have d (s : State P) (_ : T < F s) :
      beta I p * M * (F s - T) * (∑ u, W R s u) ≤
      ∑ u, W R s u * (F s - F u) := by
    have db := (abs_le.mp (driftBound b w s hw hb e r he rows (ret s))).2
    have eb : M * (F s - T) ≤ -flux (entry P b s.val) w s.val := by
      dsimp only [M,F]
      linarith only [db,ht]
    have z : (∑ u, W R s u * (F s - F u)) = - (beta I p * flux (entry P b s.val) w s.val) := by
      rw [← normalizedDrift large p b s w,← sum_neg_distrib]
      refine sum_congr rfl fun u _ => ?_
      dsimp only [F,R]
      ring1
    rw [row,mul_one,z,mul_assoc,← mul_neg]
    exact mul_le_mul_of_nonneg_left eb a.le
  have h := exchangeTail (W R) F _ T 5 ha (by norm_num) (transitionNonneg R hr)
    (reversible R) (fun s u h => stepBound R s u h w hw) d m B U hB hU size
  simpa only [row,sum_const,nsmul_eq_mul,mul_one,card_univ,F] using h

theorem exactBalance (large : 5 ≤ Fintype.card I) (p : K) (hp : 0 < p)
    (b : I → K) (w : I → I → K) :
    ∑ s : State P, flux (entry P b s.val) w s.val = 0 := by
  have st := stationaryFlow (W (P := P) (fun i => p*b i)) (reversible _)
    (fun s => score w s.val)
  simp only [normalizedDrift large p b _ w,← mul_sum] at st
  exact (mul_eq_zero.mp st).resolve_left (betaPos p hp large).ne'
end
end E743.GL.Five

-- Cell.lean
namespace E743.GL.Five
open Finset Equiv
open scoped Classical
noncomputable section
variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P : I → I → Prop}

def test (i y : I) (x z : I) : K := if i = x ∧ y = z then 1 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cellFlux (C : I → I → K) (i y : I) (s : Perm I) :
    flux C (test i y) s =
      C i (s.symm y) * normBack C i (s.symm y) -
      (∑ j, C i j * normBack C i j) * (if y = s i then 1 else 0) := by
  unfold flux
  rw [sum_eq_single i]
  · have get (j : I) : test (K := K) i y i (s j) = if s.symm y = j then 1 else 0 := by
      simp only [test,true_and,symm_apply_eq]
    simp only [inc,mul_sub,sum_sub_distrib,← sum_mul]
    have gain : (∑ j, C i j * normBack C i j * test i y i (s j)) =
        C i (s.symm y) * normBack C i (s.symm y) := by
      simp only [get,mul_ite,mul_zero,mul_one,sum_ite_eq,mem_univ,↓reduceIte]
    rw [gain]
    simp [test]
  · intro x _ hx
    simp [inc,test,Ne.symm hx]
  · simp

theorem fiveMarginal (large : 5 ≤ Fintype.card I) (b : I → K) (hb : ∀ i, 0 ≤ b i)
    (e r tol : K) (he : 0 ≤ e) (le : e ≤ tol)
    (size : e*((Fintype.card I : K)+r)+r ≤ tol*(Fintype.card I : K))
    (rows : ∀ i, |(∑ j, if P i j then b i else 0) - (Fintype.card I : K)| ≤ r)
    (ret : ∀ (s : State P) i j, |normBack (entry P b s.val) i j - 1| ≤ e)
    (i y : I) :
    let M : K := Fintype.card I
    let A : K := (Fintype.card (State P) : K) * (if P i y then b i else 0)
    let B : K := M * (∑ s : State P, if y = s.val i then (1 : K) else 0)
    |A-B| ≤ tol*(A+B) := by
  let M : K := Fintype.card I
  let C := fun s : State P => entry P b s.val
  let z := fun s : State P => if y = s.val i then (1 : K) else 0
  let G := fun s : State P => C s i (s.val.symm y) * normBack (C s) i (s.val.symm y)
  let L := fun s : State P => (∑ j, C s i j * normBack (C s) i j) * z s
  let a := if P i y then b i else 0
  have bal : ∑ s : State P, (G s - L s) = 0 := by
    have eq := exactBalance (P := P) large (1 : K) zero_lt_one b (test i y)
    simp only [cellFlux] at eq
    exact eq
  apply cellFrequency G L z a M tol _ _ bal
  · intro s
    have ca : C s i (s.val.symm y) = a := by simp [C,entry,a]
    have pos : 0 ≤ a := by unfold a; split; exact hb _; exact le_rfl
    dsimp only [G]
    rw [ca,show ∀ x : K, a*x-a = a*(x-1) from fun x => by ring1,abs_mul,abs_of_nonneg pos,mul_comm tol]
    exact mul_le_mul_of_nonneg_left ((ret s i _).trans le) pos
  · intro s
    have ck : |(∑ j, C s i j) - M| ≤ r := by
      rw [show (∑ j, C s i j) = (∑ j, if P i j then b i else 0) from
        Equiv.sum_comp s.val (fun j => if P i j then b i else 0)]
      exact rows i
    have pos (j : I) : 0 ≤ C s i j := by unfold C entry; split; exact hb _; exact le_rfl
    have t := flowDrift (C s i) (normBack (C s) i) (fun _ => 0) (-1) M e r
      (by simp) pos (ret s i) (by simp) ck
    simp only [sub_neg_eq_add,zero_add,mul_one,mul_zero,sum_const_zero,mul_neg] at t
    have q : e*(∑ j, C s i j)+r ≤ tol*M := (add_le_add
      (mul_le_mul_of_nonneg_left (show (∑ j, C s i j) ≤ M+r by
        linarith [(abs_le.mp ck).2]) he) le_rfl).trans size
    by_cases h : y = s.val i
    · simpa [L,z,h] using t.trans q
    · simp [L,z,h]
end
end E743.GL.Five

-- Walk.lean
namespace E743.GL.Five
open Finset Equiv
open scoped Classical
noncomputable section
variable {I K : Type} [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def gramCap (M D r : K) := M * D^2 + M * (3*r)
def walkCap (M D r : K) := gramCap M D r * (M * D^2) +
  (M*D)*(M*D)*r + (M*D)*(M*D)*r + M*((M*D)*r + M*r)

structure Regular (C : I → I → K) (D r : K) : Prop where
  hd : 1 ≤ D
  hrad : 0 ≤ r
  cap : ∀ i j, 0 ≤ C i j ∧ C i j ≤ D
  row : ∀ i, |(∑ j, C i j) - (Fintype.card I : K)| ≤ r
  col : ∀ j, |(∑ i, C i j) - (Fintype.card I : K)| ≤ r
  pairs : ∀ i j, j ≠ i → |(∑ k, C i k * C j k) - (Fintype.card I : K)| ≤ r

variable {D r : K} {C : I → I → K}

omit [IsStrictOrderedRing K] in
theorem Regular.permute (h : Regular C D r) (s : Perm I) :
    Regular (fun i j => C i (s j)) D r := by
  refine ⟨h.hd,h.hrad,fun i j => h.cap i (s j),?_,fun j => h.col (s j),?_⟩
  · intro i
    rw [Equiv.sum_comp s (C i)]
    exact h.row i
  · intro i j ne
    rw [Equiv.sum_comp s (fun k => C i k * C j k)]
    exact h.pairs i j ne

theorem Regular.gram (h : Regular C D r) (i : I) :
    ∑ j, |gramRow (fun x y => C x y - 1) i j| ≤ gramCap (Fintype.card I : K) D r := by
  apply centeredBudget C D r h.hrad _ h.row h.pairs
  intro x y
  rw [abs_le]
  have a := h.cap x y
  constructor <;> linarith [h.hd]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem middleExpand (u v : I → K) (C : I → I → K) :
    let M : K := Fintype.card I
    let Z := fun x y => C x y - 1
    (∑ a, ∑ b, ∑ c, u a * C a b * C b c * v c) =
      (∑ c, advance Z (advance Z u) c * v c) +
      (∑ a, u a * ((∑ b, C a b) - M)) * (∑ c, v c) +
      (∑ c, v c * ((∑ b, C b c) - M)) * (∑ a, u a) +
      M * (∑ a, u a) * (∑ c, v c) := by
  let Z := fun x y => C x y - 1
  have move (g : I → I → I → K) :
      (∑ c, ∑ b, ∑ a, g a b c) = ∑ a, ∑ b, ∑ c, g a b c := by
    simp_rw [show ∀ c, (∑ b, ∑ a, g a b c) = ∑ a, ∑ b, g a b c from fun _ => sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have eq : (∑ c, advance Z (advance Z u) c * v c) =
      ∑ a, ∑ b, ∑ c, u a * Z a b * Z b c * v c := by
    simp only [advance,sum_mul]
    exact move _
  have col : (∑ c, v c * ((∑ b, C b c) - Fintype.card I)) * (∑ a, u a) =
      ∑ a, ∑ b, ∑ c, v c * Z b c * u a := by
    rw [← move (fun a b c => v c * Z b c * u a)]
    have zs (c : I) : (∑ b, C b c) - Fintype.card I = ∑ b, Z b c := by
      simp [Z,sum_sub_distrib]
    simp only [zs,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have row : (∑ a, u a * ((∑ b, C a b) - Fintype.card I)) * (∑ c, v c) =
      ∑ a, ∑ b, ∑ c, u a * Z a b * v c := by
    have zs (a : I) : (∑ b, C a b) - Fintype.card I = ∑ b, Z a b := by
      simp [Z,sum_sub_distrib]
    simp only [zs,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have con : (Fintype.card I : K) * (∑ a, u a) * (∑ c, v c) =
      ∑ a, ∑ _b : I, ∑ c, u a * v c := by
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_mul]
    ring1
  dsimp only
  rw [eq,col,row,con]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  dsimp [Z]
  ring1

theorem Regular.walk (h : Regular C D r) (i j : I) :
    let M : K := Fintype.card I
    |walks C i j - M^3| ≤ walkCap M D r := by
  let M : K := Fintype.card I
  let u := C j
  let v := fun c => C c i
  let Z := fun x y => C x y - 1
  let R := gramCap M D r
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have hd : 0 ≤ D := le_trans zero_le_one h.hd
  have hr : 0 ≤ R := add_nonneg (mul_nonneg hm (sq_nonneg _))
    (mul_nonneg hm (mul_nonneg (by norm_num) h.hrad))
  have mass (f : I → K) (bd : ∀ a, 0 ≤ f a ∧ f a ≤ D) :
      |∑ i, f i| ≤ M*D ∧ (∑ i, f i ^ 2) ≤ M*D^2 := by
    rw [abs_of_nonneg (sum_nonneg fun a _ => (bd a).1)]
    constructor
    · simpa only [sum_const,nsmul_eq_mul,card_univ] using
        sum_le_sum (s := univ) fun a _ => (bd a).2
    · simpa only [sum_const,nsmul_eq_mul,card_univ] using
        sum_le_sum (s := univ) fun a _ => pow_le_pow_left₀ (bd a).1 (bd a).2 2
  have su := mass u (h.cap j)
  have sv := mass v (fun c => h.cap c i)
  have zz := fourWalk Z R hr h.gram u v
  have sqb : (∑ c, advance Z (advance Z u) c * v c)^2 ≤ (R*(M*D^2))^2 := by
    refine zz.trans ?_
    rw [mul_assoc,mul_pow R, sq (M*D^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul su.2 sv.2 (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg hm (sq_nonneg _))) (sq_nonneg _)
  have term : |∑ c, advance Z (advance Z u) c * v c| ≤ R*(M*D^2) := by
    have nneg := mul_nonneg hr (mul_nonneg hm (sq_nonneg D))
    by_contra! lt
    have z := mul_pos (sub_pos.mpr lt) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt nneg lt) nneg)
    rw [mul_comm, ← sq_sub_sq, sq_abs] at z
    exact (not_lt_of_ge sqb) (sub_pos.mp z)
  have mix (f g : I → K) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ D)
      (hg : |∑ i, g i| ≤ M*D) (err : I → K) (he : ∀ a, |err a| ≤ r) :
      |(∑ a, f a * err a) * (∑ c, g c)| ≤ (M*D)*(M*D)*r := by
    have z := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (s := univ) fun a _ =>
      show |f a * err a| ≤ D*r by
        rw [abs_mul,abs_of_nonneg (hf a).1]
        exact mul_le_mul (hf a).2 (he a) (abs_nonneg _) hd)
    simp only [sum_const,card_univ,nsmul_eq_mul] at z
    rw [abs_mul]
    exact (mul_le_mul z hg (abs_nonneg _) (mul_nonneg hm (mul_nonneg hd h.hrad))).trans
      (le_of_eq (by dsimp [M]; ring1))
  have row := mix u v (h.cap j) sv.1 _ h.row
  have col := mix v u (fun c => h.cap c i) su.1 _ h.col
  have last : |M * (∑ a, u a) * (∑ c, v c) - M^3| ≤ M*((M*D)*r + M*r) := by
    rw [show M * (∑ a, u a) * (∑ c, v c) - M^3 =
      M * ((∑ a, u a) * ((∑ c, v c) - M) + M * ((∑ a, u a) - M)) by ring1,
      abs_mul,abs_of_nonneg hm]
    apply mul_le_mul_of_nonneg_left _ hm
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul su.1 (h.col i) (abs_nonneg _) (mul_nonneg hm hd)
    · rw [abs_mul,abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left (h.row j) hm
  have combine {a b c d : K} (ab : |a| ≤ b) (cd : |c| ≤ d) : |a+c| ≤ b+d :=
    (abs_add_le _ _).trans (add_le_add ab cd)
  dsimp only
  unfold walks
  rw [middleExpand u v C,add_sub_assoc]
  exact combine (combine (combine term row) col) last

variable [DecidableEq I]
theorem Regular.returns (h : Regular C D r) (s : Perm I) (i j : I) :
    let M : K := Fintype.card I
    let B := fun i j => C i (s j)
    |normBack B i j - 1| ≤ (walkCap M D r + 9*M^2*D^4) / M^3 := by
  let H := h.permute s
  have w := H.walk i j
  have pos := le_trans (abs_nonneg _) w
  exact returnError _ D _ (zero_le_one.trans h.hd) pos H.cap (fun x y _ => H.walk x y) i j
end
end E743.GL.Five

-- Restricted.lean
namespace E743.GL.Five
open Finset Equiv
open scoped Classical
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P : I → I → Prop} {b : I → K} {D r : K}

def matrix (P : I → I → Prop) (b : I → K) (i j : I) := if P i j then b i else 0

theorem existsState (h : Regular (matrix P b) D r)
    (hr : r ≤ (Fintype.card I : K))
    (gap : D^2 * gramCap (Fintype.card I : K) D r < ((Fintype.card I : K) - r)^2) :
    Nonempty (State P) := by
  let M : K := Fintype.card I
  let A := fun i => univ.filter (P i)
  have hall (S : Finset I) : S.card ≤ (S.biUnion A).card := by
    by_contra! ht
    let T := (S.biUnion A)ᶜ
    have hs : S.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) ht)
    have big : Fintype.card I < S.card + T.card := by
      dsimp [T]
      rw [card_compl]
      have := card_le_univ (S.biUnion A)
      omega
    have miss (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ T) : ¬ P i j :=
      fun pr => mem_compl.mp hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,pr⟩⟩)
    have ar : (S.card : K) * T.card ≤ gramCap M D r :=
      gramHole _ _ h.gram S T hs fun i hi j hj => by simp [matrix,miss i hi j hj]
    have bound (U : Finset I) (g : I → K) (hc : ∀ i, g i ≤ D)
        (ne : |(∑ i, g i)-M| ≤ r) (van : ∀ i ∈ U, g i = 0) :
        M-r ≤ ((Uᶜ.card : ℕ) : K)*D := by
      have l := (abs_le.mp ne).1
      rw [← sum_add_sum_compl U g,sum_eq_zero van,zero_add] at l
      have u := sum_le_sum (s := Uᶜ) fun i _ => hc i
      rw [sum_const,nsmul_eq_mul] at u
      linarith only [u,l]
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj⟩ : T.Nonempty := card_pos.mp (by have := card_le_univ S; omega)
    have dn := le_trans zero_le_one h.hd
    have t := bound T (matrix P b i) (fun v => (h.cap i v).2) (h.row i)
      fun v hv => by simp [matrix,miss i hi v hv]
    have s := bound S (fun u => matrix P b u j) (fun u => (h.cap u j).2) (h.col j)
      fun u hu => by simp [matrix,miss u hu j hj]
    have up : M-r ≤ (S.card : K)*D := t.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by rw [card_compl]; omega)) dn)
    have vp : M-r ≤ (T.card : K)*D := s.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by rw [card_compl]; omega)) dn)
    have m := mul_le_mul up vp (sub_nonneg.mpr hr) (mul_nonneg (Nat.cast_nonneg _) dn)
    have a := mul_le_mul_of_nonneg_left ar (sq_nonneg D)
    exact (not_le.mpr gap) (by dsimp only [M] at m a; linarith only [m,a])
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun i => (mem_filter.mp (hf i)).2⟩⟩

def errBack (M D r : K) := (walkCap M D r + 9*M^2*D^4) / M^3

theorem bijectionLaw (large : 5 ≤ Fintype.card I) (h : Regular (matrix P b) D r)
    (hb : ∀ i, 0 ≤ b i) (hr : r ≤ (Fintype.card I : K))
    (gap : D^2 * gramCap (Fintype.card I : K) D r < ((Fintype.card I : K) - r)^2)
    (p : K) (hp : 0 < p) (cap : ∀ x, p*b x ≤ 1) :
    let M : K := Fintype.card I
    let e := errBack M D r
    Nonempty (State P) ∧
    (∀ tol : K, e ≤ tol → e*(M+r)+r ≤ tol*M → ∀ i y,
      let A := (Fintype.card (State P) : K) * matrix P b i y
      let B := M * (∑ s : State P, if y = s.val i then (1 : K) else 0)
      |A-B| ≤ tol*(A+B)) ∧
    (∀ (w : I → I → K), (∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) →
      ∀ T B U : K, ∀ m : ℕ, 0 ≤ B → 0 ≤ U →
      centerSum P b w + M*(e*(M+r)+r) ≤ M*T →
      (2*(m:K)+1)*5^2 ≤ (beta I p * M) * B →
      ((univ.filter (fun s : State P => T+U ≤ score w s.val)).card : K) * U^(2*m) ≤
      B^m * (Fintype.card (State P) : K)) := by
  have ex := existsState h hr gap
  have ret (s : State P) (i j : I) :
      |normBack (entry P b s.val) i j - 1| ≤ errBack (Fintype.card I : K) D r :=
    h.returns s.val i j
  obtain ⟨s⟩ := ex
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have pos := (abs_nonneg _).trans (ret s i i)
  refine ⟨⟨s⟩,?_,?_⟩
  · intro tol e a x y
    exact fiveMarginal large b hb _ _ tol pos e a h.row ret x y
  · intro w hw
    exact fiveTail large p hp b hb cap w hw _ _ pos h.row ret
end
end E743.GL.Five

-- Pin.lean
namespace E743.GL.Five
open Finset Equiv
open scoped Classical
noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem subSum (u : J ↪ I) (a : I → K) (L r : K)
    (hl : 1 ≤ L) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ L)
    (bd : |(∑ i, a i) - (Fintype.card I : K)| ≤ r) :
    |(∑ j, a (u j)) - (Fintype.card J : K)| ≤
      r + ((Fintype.card I : K) - Fintype.card J)*L := by
  let U := univ.map u
  have count : (Uᶜ.card : K) + Fintype.card J = Fintype.card I := by
    have c : Uᶜ.card + Fintype.card J = Fintype.card I := by
      rw [card_compl,show U.card = Fintype.card J by simp [U]]
      exact Nat.sub_add_cancel (Fintype.card_le_of_injective u u.injective)
    exact_mod_cast c
  have v := sum_add_sum_compl U a
  rw [show ∑ i ∈ U, a i = ∑ j, a (u j) from sum_map univ u a] at v
  have s : 0 ≤ ∑ i ∈ Uᶜ, a i := sum_nonneg fun i _ => (ha i).1
  have t := sum_le_sum (s := Uᶜ) fun i _ => (ha i).2
  rw [sum_const,nsmul_eq_mul] at t
  have nd : 0 ≤ (Fintype.card I : K) - Fintype.card J := by
    linarith only [count,Nat.cast_nonneg (α := K) Uᶜ.card]
  have w := mul_le_mul_of_nonneg_left hl nd
  rw [abs_le] at bd ⊢
  constructor <;> nlinarith only [bd.1,bd.2,v,s,t,nd,w,congrArg (fun z => z*L) count]

variable {D r : K} {C : I → I → K}

theorem Regular.minor (h : Regular C D r) (u v : J ↪ I) :
    Regular (fun i j => C (u i) (v j)) D
      (r + ((Fintype.card I : K) - Fintype.card J)*D^2) := by
  have sq : D ≤ D^2 := by nlinarith [h.hd]
  have nd : 0 ≤ (Fintype.card I : K) - Fintype.card J := by
    apply sub_nonneg.mpr
    exact_mod_cast Fintype.card_le_of_injective u u.injective
  have c (i j) : 0 ≤ C i j ∧ C i j ≤ D^2 := ⟨(h.cap i j).1, (h.cap i j).2.trans sq⟩
  refine ⟨h.hd,add_nonneg h.hrad (mul_nonneg nd (sq_nonneg _)),fun i j => h.cap _ _,
    fun i => subSum v _ _ _ (h.hd.trans sq) (c _) (h.row (u i)),
    fun j => subSum u (fun i => C i (v j)) _ _ (h.hd.trans sq) (fun i => c _ _) (h.col (v j)),?_⟩
  intro i j ne
  apply subSum v (fun k => C (u i) k * C (u j) k) _ _ (h.hd.trans sq) _
    (h.pairs _ _ (u.injective.ne ne))
  intro k
  refine ⟨mul_nonneg (h.cap _ _).1 (h.cap _ _).1,?_⟩
  rw [pow_two]
  exact mul_le_mul (h.cap _ _).2 (h.cap _ _).2 (h.cap _ _).1 (zero_le_one.trans h.hd)

variable (P : I → I → Prop) (s : Perm I) (A : Finset I)

abbrev Free (A : Finset I) := {x // x ∉ A}
abbrev Pinned := {σ : State P // ∀ i ∈ A, σ.val i = s i}
def reduced (x y : Free A) := P x.val (s y.val)

def liftState (okA : ∀ i ∈ A, P i (s i)) (t : State (reduced P s A)) : Pinned P s A := by
  refine ⟨⟨(Perm.ofSubtype t.val).trans s,?_⟩,?_⟩
  · intro i
    rw [trans_apply]
    by_cases hi : i ∉ A
    · rw [Perm.ofSubtype_apply_of_mem  (p := fun x => x ∉ A) _ hi]
      exact t.property ⟨i,hi⟩
    · rw [Perm.ofSubtype_apply_of_not_mem  (p := fun x => x ∉ A) _ hi]
      exact okA i (not_not.mp hi)
  · intro i hi
    change s (Perm.ofSubtype t.val i) = s i
    rw [Perm.ofSubtype_apply_of_not_mem  (p := fun x => x ∉ A) _ (not_not.mpr hi)]

def completionEquiv (okA : ∀ i ∈ A, P i (s i)) :
    State (reduced P s A) ≃ Pinned P s A := by
  apply Equiv.ofBijective (liftState P s A okA)
  constructor
  · intro t v eq
    apply Subtype.ext
    ext x
    have hx := congrArg (fun z : Pinned P s A => z.val.val x.val) eq
    change s (Perm.ofSubtype t.val x.val) = s (Perm.ofSubtype v.val x.val) at hx
    rw [Perm.ofSubtype_apply_of_mem  (p := fun x => x ∉ A) _ x.property,Perm.ofSubtype_apply_of_mem  (p := fun x => x ∉ A) _ x.property] at hx
    exact s.injective hx
  · intro z
    let f : Perm I := z.val.val.trans s.symm
    have fx (i) (hi : i ∈ A) : f i = i := by simp [f,z.property i hi]
    have pres (i) : f i ∉ A ↔ i ∉ A := by
      constructor
      · intro h a
        exact h ((fx i a).symm ▸ a : f i ∈ A)
      · intro h a
        exact h ((f.injective (fx (f i) a)) ▸ a)
    let t := f.subtypePerm (p := fun i => i ∉ A) pres
    have leg : Legal (reduced P s A) t := by
      intro x
      change P x.val (s (s.symm (z.val.val x.val)))
      rw [apply_symm_apply]
      exact z.val.property x.val
    refine ⟨⟨t,leg⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    ext i
    change s (Perm.ofSubtype t i) = z.val.val i
    by_cases hi : i ∉ A
    · rw [Perm.ofSubtype_apply_of_mem  (p := fun x => x ∉ A) _ hi]
      exact apply_symm_apply s _
    · rw [Perm.ofSubtype_apply_of_not_mem  (p := fun x => x ∉ A) _ hi]
      exact (z.property i (not_not.mp hi)).symm

theorem freeSize :
    Fintype.card (Free A) = Fintype.card I - A.card := by
  rw [Fintype.card_subtype_compl (fun x => x ∈ A)]
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem pinnedCount (okA : ∀ i ∈ A, P i (s i)) (x : Free A) :
    (∑ t : State (reduced P s A), if x = t.val x then (1 : K) else 0) =
      (Fintype.card (Pinned P s (insert x.val A)) : K) := by
  let e := completionEquiv P s A okA
  let V := fun z : Pinned P s A => z.val.val x.val = s x.val
  let g : Pinned P s (insert x.val A) ≃ {z : Pinned P s A // V z} := {
    toFun := fun z => ⟨⟨z.val,fun i hi => z.property i (mem_insert_of_mem hi)⟩,
      z.property x.val (mem_insert_self _ _)⟩
    invFun := fun z => ⟨z.val.val,fun i hi => by
      rcases mem_insert.mp hi with rfl|h
      · exact z.property
      · exact z.val.property _ h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr g,Fintype.card_subtype V,← sum_boole,← Equiv.sum_comp e]
  refine sum_congr rfl fun t _ => ?_
  have eq : V (e t) ↔ x = t.val x := by
    change s (Perm.ofSubtype t.val x.val) = s x.val ↔ _
    rw [Perm.ofSubtype_apply_of_mem (p := fun i => i ∉ A) _ x.property,s.apply_eq_iff_eq]
    exact Subtype.ext_iff.symm.trans eq_comm
  simp only [eq]

variable {b : I → K}

/-- A guard involving only sizes and the original error. -/
def feasible (M q : ℕ) (D r t : K) :=
  let L : K := (M-q : ℕ)
  let a := r + (q : K)*D^2
  let e := errBack L D a
  5 ≤ M-q ∧ 0 ≤ e ∧ e ≤ t ∧ e*(L+a)+a ≤ t*L

theorem pinnedStep (s : Perm I) (h : Regular (matrix P b) D r)
    (hb : ∀ i, 0 ≤ b i) (okA : ∀ i ∈ A, P i (s i)) (i : I) (hi : i ∉ A)
    (okI : P i (s i)) (t : K) (guard : feasible (Fintype.card I) A.card D r t) :
    let L : K := (Fintype.card I - A.card : ℕ)
    let X := (Fintype.card (Pinned P s A) : K) * b i
    let Y := L * (Fintype.card (Pinned P s (insert i A)) : K)
    |X-Y| ≤ t*(X+Y) := by
  let u : Free A ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  let v : Free A ↪ I := u.trans s.toEmbedding
  let c : Free A → K := fun x => b x.val
  have sm : Regular (matrix (reduced P s A) c) D (r+(A.card:K)*D^2) := by
    have a := h.minor u v
    rw [freeSize,Nat.cast_sub (card_le_univ A),sub_sub_cancel] at a
    exact a
  unfold feasible at guard
  dsimp only at guard
  rw [← freeSize A] at guard
  obtain ⟨large,pos,le,size⟩ := guard
  let x : Free A := ⟨i,hi⟩
  have z := fiveMarginal (P := reduced P s A) large c (fun j => hb j.val) _ _ _ pos le size
    sm.row (fun f => sm.returns f.val) x x
  dsimp only at z
  have xx : reduced P s A x x := okI
  rw [if_pos xx,pinnedCount P s A okA x,Fintype.card_congr (completionEquiv P s A okA),
    freeSize] at z
  exact z

theorem chainBound (t : K) (ht : 0 ≤ t) (ht' : t ≤ 1) (a f x y c L : K) (m : ℕ)
    (hf : 0 ≤ f) (hc : 0 ≤ c)
    (ih : (1-t)^m*a ≤ (1+t)^m*(f*x) ∧ (1-t)^m*(f*x) ≤ (1+t)^m*a)
    (h2 : |x*c-L*y| ≤ t*(x*c+L*y)) :
    (1-t)^(m+1)*(a*c) ≤ (1+t)^(m+1)*(L*f*y) ∧
    (1-t)^(m+1)*(L*f*y) ≤ (1+t)^(m+1)*(a*c) := by
  have lo : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hi : 0 ≤ 1+t := add_nonneg zero_le_one ht
  rw [abs_le] at h2
  rw [pow_succ,pow_succ]
  constructor
  · have u := mul_le_mul_of_nonneg_right ih.1 (mul_nonneg lo hc)
    have v := mul_le_mul_of_nonneg_right h2.2 (mul_nonneg (pow_nonneg hi m) hf)
    linarith only [u,v]
  · have u := mul_le_mul_of_nonneg_right ih.2 (mul_nonneg hi hc)
    have v := mul_le_mul_of_nonneg_right h2.1 (mul_nonneg (pow_nonneg lo m) hf)
    linarith only [u,v]

theorem jointLaw (h : Regular (matrix P b) D r)
    (hb : ∀ i, 0 ≤ b i) (okA : ∀ i ∈ A, P i (s i))
    (t : K) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (guard : ∀ q < A.card, feasible (Fintype.card I) q D r t) :
    let X := (Fintype.card (State P) : K) * ∏ i ∈ A, b i
    let Y := ((Fintype.card I).descFactorial A.card : K) * Fintype.card (Pinned P s A)
    (1-t)^A.card*X ≤ (1+t)^A.card*Y ∧ (1-t)^A.card*Y ≤ (1+t)^A.card*X := by
  induction A using Finset.induction_on with
  | empty =>
    have e : Pinned P s ∅ ≃ State P := {
      toFun := fun z => z.val
      invFun := fun z => ⟨z,by simp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    simp [Fintype.card_congr e]
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi] at guard
    have ok : ∀ j ∈ A, P j (s j) := fun j hj => okA j (mem_insert_of_mem hj)
    have a := ih ok (fun q hq => guard q (Nat.lt_succ_of_lt hq))
    have step := pinnedStep P A s h hb ok i hi (okA i (mem_insert_self _ _)) t
      (guard A.card (Nat.lt_succ_self _))
    dsimp only at a step ⊢
    rw [card_insert_of_notMem hi,Nat.descFactorial_succ,Nat.cast_mul,prod_insert hi,
      mul_comm (b i),← mul_assoc (Fintype.card (State P) : K)]
    exact chainBound t ht ht' _ _ _ _ _ _ _ (Nat.cast_nonneg _) (hb i) a step

end
end E743.GL.Five

-- Exposure.lean
namespace E743.GL
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Prefix mass on histories. Bad prefixes are killed before extending.
    The error budget pays their unconditional mass, not a conditional ratio. -/
theorem historyStep {I : Type*} [Fintype I] [DecidableEq I] (w p : I → K) (bad : Finset I)
    (l u b : K) (hw : ∀ i, 0 ≤ w i) (hl : l ≤ 1) (hu : 0 ≤ u)
    (hb : ∑ i ∈ bad, w i ≤ b)
    (hp : ∀ i ∉ bad, l ≤ p i ∧ p i ≤ u) :
    l * (∑ i, w i) - b ≤ ∑ i ∈ badᶜ, w i * p i ∧
    ∑ i ∈ badᶜ, w i * p i ≤ u * ∑ i, w i := by
  have dec : (∑ i ∈ bad, w i) + ∑ i ∈ badᶜ, w i = ∑ i, w i := sum_add_sum_compl bad w
  constructor
  · have h : l * (∑ i ∈ bad, w i) ≤ b :=
      (mul_le_of_le_one_left (sum_nonneg fun i _ => hw i) hl).trans hb
    have lo : l * (∑ i ∈ badᶜ, w i) ≤ ∑ i ∈ badᶜ, w i * p i := by
      rw [mul_comm, sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hp i (mem_compl.mp hi)).1 (hw i)
    rw [← dec, mul_add]
    linarith
  · have h : 0 ≤ u * (∑ i ∈ bad, w i) := mul_nonneg hu (sum_nonneg fun i _ => hw i)
    have up : (∑ i ∈ badᶜ, w i * p i) ≤ u * ∑ i ∈ badᶜ, w i := by
      rw [mul_comm, sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hp i (mem_compl.mp hi)).2 (hw i)
    rw [← dec, mul_add]
    linarith

/-- Distinct probability factors may depend on the class and the prescribed map.
    No assumption of independence of successive exposures is used. -/
theorem prefixProduct (a l u b : ℕ → K) (m : ℕ) (init : a 0 = 1)
    (bounds : ∀ j < m, 0 ≤ l j ∧ l j ≤ 1 ∧ 0 ≤ u j ∧ 0 ≤ b j)
    (h : ∀ j < m, l j * a j - b j ≤ a (j+1) ∧ a (j+1) ≤ u j * a j) :
    (∏ j ∈ range m, l j) - (∑ j ∈ range m, b j) ≤ a m ∧
    a m ≤ ∏ j ∈ range m, u j := by
  induction m with
  | zero => simp [init]
  | succ m ih =>
    have old := ih (fun j hj => bounds j (by omega)) (fun j hj => h j (by omega))
    obtain ⟨hl,hl',hu,_⟩ := bounds m (by omega)
    obtain ⟨h1,h2⟩ := h m (by omega)
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hb : 0 ≤ ∑ j ∈ range m, b j :=
      sum_nonneg fun j hj => (bounds j (by have := mem_range.mp hj; omega)).2.2.2
    constructor
    · linarith only [h1, mul_le_mul_of_nonneg_left old.1 hl,
        mul_le_of_le_one_left hb hl']
    · rw [mul_comm _ (u m)]
      exact h2.trans (mul_le_mul_of_nonneg_left old.2 hu)

/-- Renormalizing on success changes an event's mass by at most the total failure mass. -/
theorem retryBound (a s b : K) (ha : 0 ≤ a) (hs : a ≤ s) (pos : 0 < s)
    (up : s ≤ 1) (fail : 1 - s ≤ b) : a ≤ a / s ∧ a / s ≤ a + b := by
  constructor
  · exact (le_div_iff₀ pos).mpr (mul_le_of_le_one_right ha up)
  · apply (div_le_iff₀ pos).mpr
    linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr up),
      mul_le_mul_of_nonneg_right fail pos.le]

/-- A stopped sequence of finite history distributions followed by a fresh
    attempt on failure. The pointwise bound need only hold on good histories. -/
theorem exposedLaw {I : Type*} [Fintype I] [DecidableEq I]
    (w p : ℕ → I → K) (bad : ℕ → Finset I) (l u b : ℕ → K)
    (m : ℕ) (s f : K) (init : ∑ i, w 0 i = 1)
    (hw : ∀ j i, 0 ≤ w j i)
    (bounds : ∀ j < m, 0 ≤ l j ∧ l j ≤ 1 ∧ 0 ≤ u j ∧ 0 ≤ b j)
    (hb : ∀ j < m, ∑ i ∈ bad j, w j i ≤ b j)
    (hp : ∀ j < m, ∀ i ∉ bad j, l j ≤ p j i ∧ p j i ≤ u j)
    (transition : ∀ j < m, ∑ i, w (j+1) i = ∑ i ∈ (bad j)ᶜ, w j i * p j i)
    (hs : ∑ i, w m i ≤ s) (pos : 0 < s) (up : s ≤ 1) (fail : 1-s ≤ f) :
    (∏ j ∈ range m, l j) - (∑ j ∈ range m, b j) ≤ (∑ i, w m i) / s ∧
    (∑ i, w m i) / s ≤ (∏ j ∈ range m, u j) + f := by
  have est := prefixProduct (fun j => ∑ i, w j i) l u b m init bounds (by
    intro j hj
    rw [transition j hj]
    exact historyStep (w j) (p j) (bad j) _ _ _ (hw j) (bounds j hj).2.1
      (bounds j hj).2.2.1 (hb j hj) (hp j hj))
  have h := retryBound _ _ _ (sum_nonneg fun i _ => hw m i) hs pos up fail
  exact ⟨est.1.trans h.1, h.2.trans (add_le_add est.2 le_rfl)⟩

end E743.GL

-- Survival.lean
namespace E743.GL
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- No independence assumption. W counts the hits on the tested star.
    The factorial moment counts ordered pairs of distinct hits. -/
theorem surviveHits {Ω : Type*} [Fintype Ω] (p : Ω → K) (W : Ω → ℕ)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (g e c : K) (one : |(∑ i, p i * (W i : K)) - g| ≤ e)
    (two : (∑ i, p i * ((W i : K) * ((W i : K) - 1))) ≤ c) :
    |(∑ i, p i * (if W i = 0 then 1 else 0)) - (1 - g)| ≤ e + c / 2 := by
  let x : Ω → K := fun i => if W i = 0 then 1 else 0
  have step (i : Ω) : 0 ≤ x i + (W i : K) - 1 ∧
      2 * (x i + (W i : K) - 1) ≤ (W i : K) * ((W i : K) - 1) := by
    by_cases h : W i = 0
    · simp [x,h]
    by_cases h' : W i = 1
    · simp [x,h']
    have l : (2 : K) ≤ W i := by exact_mod_cast show 2 ≤ W i by omega
    simp only [x,if_neg h,zero_add]
    constructor
    · linarith
    · linarith only [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ (W i : K) - 1 by linarith)]
  have lo : 0 ≤ ∑ i, p i * (x i + (W i : K) - 1) :=
    sum_nonneg fun i _ => mul_nonneg (hp i) (step i).1
  have hi : 2 * (∑ i, p i * (x i + (W i : K) - 1)) ≤ c := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) two
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (step i).2 (hp i)
  simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,norm,x] at lo hi
  obtain ⟨l,u⟩ := abs_le.mp one
  apply abs_le.mpr
  constructor <;> linarith only [lo,hi,l,u]

/-- Pointwise survival bounds sum on a test set fixed by the past. -/
theorem sumSurvival {I : Type*} (S : Finset I) (P : I → K) (q e : K)
    (h : ∀ i ∈ S, |P i - q| ≤ e) :
    |(∑ i ∈ S, P i) - S.card * q| ≤ S.card * e := by
  have t := (abs_sum_le_sum_abs (fun i => P i - q) S).trans (sum_le_sum h)
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul] using t

/-- Stop at the first breach. Assumptions only concern prefixes strictly
    before each test, and the boundary time is covered. -/
theorem stoppedBarrier (x : ℕ → K) (a r L : K) (hr : 0 ≤ r) (m : ℕ)
    (step : ∀ j ≤ m, (∀ i < j, x i < L) → x j ≤ a + r * ∑ i ∈ range j, x i)
    (room : ∀ j ≤ m, a * (1+r)^j < L) :
    ∀ j ≤ m, x j ≤ a * (1+r)^j ∧ x j < L := by
  have geom (j : ℕ) : a + r * ∑ i ∈ range j, a * (1+r)^i = a * (1+r)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
      ring1
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have low := step j hj fun i hi => (ih i hi (hi.le.trans hj)).2
    have h : x j ≤ a * (1+r)^j := by
      refine low.trans ?_
      conv_rhs => rw [← geom j]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hr)
      exact fun i hi => (ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega)).1
    exact ⟨h,h.trans_lt (room j hj)⟩

/-- Test a single star against any joint law of deletions.
    The two input bounds are marginal (per edge) and joint (per pair). -/
theorem starSurvival {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (p : Ω → K) (D : Ω → Finset I)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (g e c : K)
    (one : ∀ x, |(∑ w, p w * (if x ∈ D w then 1 else 0)) - g| ≤ e)
    (two : ∀ x y, y ≠ x →
      (∑ w, p w * ((if x ∈ D w then 1 else 0) * (if y ∈ D w then 1 else 0))) ≤ c) :
    |(∑ w, p w * (if (D w).card = 0 then 1 else 0)) - (1 - Fintype.card I * g)| ≤
      Fintype.card I * e + Fintype.card I * ((Fintype.card I - 1 : ℕ) : K) * c / 2 := by
  let F (w : Ω) (x : I) : K := if x ∈ D w then 1 else 0
  have size (w : Ω) : ∑ x, F w x = ((D w).card : K) := by simp [F]
  have diag (w : Ω) (x : I) : F w x * (∑ y ∈ univ.erase x, F w y) =
      F w x * (((D w).card : K) - 1) := by
    rw [sum_erase_eq_sub (mem_univ x),size]
    by_cases h : x ∈ D w <;> simp [F,h]
  have pair (w : Ω) : ((D w).card : K) * (((D w).card : K) - 1) =
      ∑ x, ∑ y ∈ univ.erase x, F w x * F w y := by
    simp only [← mul_sum,diag,← sum_mul,size]
  apply surviveHits p (fun w => (D w).card) hp norm
  · have h := sumSurvival univ (fun x => ∑ w, p w * F w x) g e (fun x _ => one x)
    rw [sum_comm] at h
    simpa only [← mul_sum,size,card_univ] using h
  · simp only [pair, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x : I, ((Fintype.card I - 1 : ℕ) : K) * c := by
        refine sum_le_sum fun x _ => ?_
        rw [sum_comm]
        have h := sum_le_sum (s := univ.erase x) (fun y hy => two x y (mem_erase.mp hy).1)
        simpa only [F,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ x),card_univ] using h
      _ = _ := by simp [mul_assoc]

end E743.GL

-- Local.lean
namespace E743.GL.Five
open Finset
open scoped Classical
noncomputable section
variable {K I V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype I] [DecidableEq I]

def budget (D a : K) := 10*D^4 + (5*D^2+D+1)*a

theorem backExact {M : K} (hM : 0 < M) (D a : K) :
    errBack M D a * M = budget D a := by
  unfold errBack walkCap gramCap budget
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 hM.ne')]
  ring1

theorem allGuards {M H : ℕ} {D r t : K} (hd : 1 ≤ D) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (big : H+5 ≤ M)
    (small : let a := r+(H : K)*D^2
             2*budget D a+a ≤ t*((M-H : ℕ) : K)) :
    ∀ j ≤ H, feasible M j D r t := by
  intro j hj
  let L : K := ((M-j : ℕ) : K)
  let a := r+(j : K)*D^2
  have hD : 0 ≤ D := le_trans zero_le_one hd
  have hL : 0 < L := by unfold L; exact_mod_cast (show 0 < M-j by omega)
  have ha : 0 ≤ a := add_nonneg hr (by positivity)
  have ha' : a ≤ r+(H : K)*D^2 := add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (sq_nonneg D))
  have hc : 0 ≤ 5*D^2+D+1 := by positivity
  have hb : 0 ≤ budget D a := by unfold budget; positivity
  have hb' : budget D a ≤ budget D (r+(H : K)*D^2) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left ha' hc)
  have bound : 2*budget D a+a ≤ t*L :=
    (add_le_add (mul_le_mul_of_nonneg_left hb' (by norm_num)) ha').trans
      (small.trans (mul_le_mul_of_nonneg_left (by unfold L; exact_mod_cast (show M-H ≤ M-j by omega)) ht))
  have he := backExact hL D a
  have hn : 0 ≤ errBack L D a := nonneg_of_mul_nonneg_left (he.symm ▸ hb : 0 ≤ errBack L D a * L) hL
  have haL : a ≤ L := by linarith [mul_le_mul_of_nonneg_right ht' hL.le]
  refine ⟨by omega, hn, (mul_le_mul_iff_left₀ hL).mp ?_, ?_⟩
  · change errBack L D a * L ≤ t*L
    linarith
  · change errBack L D a * (L+a) + a ≤ t*L
    linarith only [he,bound,mul_le_mul_of_nonneg_left haL hn]

variable {P : I → I → Prop} {b : I → K} {D r t : K}

omit [DecidableEq I] in
/-- The same guard used for local probabilities implies the Hall gap. -/
theorem guardHall (h : Regular (matrix P b) D r) (ht : t ≤ 1/2)
    (g : feasible (Fintype.card I) 0 D r t) :
    r ≤ (Fintype.card I : K) ∧
    D^2 * gramCap (Fintype.card I : K) D r < ((Fintype.card I : K) - r)^2 := by
  simp only [feasible, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at g
  let M : K := Fintype.card I
  have hM : 0 < M := by unfold M; exact_mod_cast (show 0 < Fintype.card I by have := g.1; omega)
  have hr := h.hrad
  have hd : 0 ≤ D := le_trans zero_le_one h.hd
  have cap : budget D r + r ≤ M/2 := by
    linarith only [backExact hM D r, mul_le_mul_of_nonneg_right ht hM.le,
      g.2.2.2, mul_nonneg g.2.1 hr]
  unfold budget at cap
  have hh : D^4+3*D^2*r < M/3 := by
    have hpos : 0 < D := lt_of_lt_of_le zero_lt_one h.hd
    have hx : D^2*r ≤ M/10 := by
      linarith only [cap,hr,show 0 ≤ D^4 by positivity,mul_nonneg hd hr]
    linarith only [cap,hM,hr,hx,show 0 < D^4 by positivity,mul_nonneg hd hr]
  have hhalf : r ≤ M/2 := by
    linarith only [cap,show 0 ≤ 10*D^4 by positivity,show 0 ≤ (5*D^2+D+1)*r by positivity]
  have hthird : r ≤ M/4 := by
    linarith only [cap,show 0 ≤ 10*D^4 by positivity,show 0 ≤ (5*D^2+D)*r by positivity]
  constructor
  · change r ≤ M
    linarith
  · change D^2 * gramCap M D r < (M-r)^2
    unfold gramCap
    linarith only [mul_lt_mul_of_pos_left hh hM, mul_nonneg (show 0 ≤ M/4-r by linarith)
      (show 0 ≤ M+M*3/4-r by linarith),sq_nonneg M]

def chance (P : I → I → Prop) (i : I) (A : Finset I) : K :=
  (∑ σ : State P, if σ.val i ∈ A then (1 : K) else 0) / Fintype.card (State P)

/-- A test may be an entire neighbourhood. The error is relative even on a singleton. -/
theorem testLaw (h : Regular (matrix P b) D r)
    (hb : ∀ i, 0 ≤ b i) (hD : ∀ i, b i ≤ D)
    (ht : t ≤ 1/2) (g : feasible (Fintype.card I) 0 D r t)
    (i : I) (A : Finset I) :
    let s := ∑ y ∈ A, matrix P b i y
    let w := (Fintype.card I : K) * chance P i A
    Nonempty (State P) ∧ |s-w| ≤ t*(s+w) := by
  have hpos : 0 < D := lt_of_lt_of_le zero_lt_one h.hd
  obtain ⟨hr,gap⟩ := guardHall h ht g
  simp only [feasible, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at g
  obtain ⟨hs,law,_⟩ := bijectionLaw g.1 h hb hr gap D⁻¹ (inv_pos.mpr hpos)
    (fun j => by rw [inv_mul_le_iff₀ hpos, mul_one]; exact hD j)
  refine ⟨hs,?_⟩
  let L : K := Fintype.card (State P)
  let M : K := Fintype.card I
  have hl : 0 < L := by unfold L; exact_mod_cast Fintype.card_pos_iff.mpr hs
  let s := ∑ y ∈ A, matrix P b i y
  let a : K := ∑ σ : State P, if σ.val i ∈ A then 1 else 0
  have eq : (∑ y ∈ A, ∑ σ : State P, if y = σ.val i then (1 : K) else 0) = a := by
    rw [sum_comm]; simp [a]
  have h1 : |L*s-M*a| ≤ t*(L*s+M*a) := by
    unfold s
    rw [← eq, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun y _ => law t g.2.2.1 g.2.2.2 i y)
  change |s - M*(a/L)| ≤ t*(s + M*(a/L))
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [← abs_of_pos hl, ← abs_mul, abs_of_pos hl, mul_left_comm L t, mul_sub, mul_add,
    mul_left_comm L M, mul_div_cancel₀ _ hl.ne']
  exact h1

theorem cellLaw (h : Regular (matrix P b) D r)
    (hb : ∀ i, 0 ≤ b i) (hD : ∀ i, b i ≤ D)
    (ht : t ≤ 1/2) (g : feasible (Fintype.card I) 0 D r t)
    (i y : I) :
    (Fintype.card I : K) * chance P i {y} ≤ 3*D := by
  have e := (testLaw h hb hD ht g i {y}).2
  rw [sum_singleton] at e
  have hx := h.cap i y
  have hn : 0 ≤ (Fintype.card I : K) * chance P i {y} := by
    unfold chance
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (sum_nonneg fun _ _ => by split <;> simp) (Nat.cast_nonneg _))
  linarith only [(abs_le.mp e).1,hx.2,mul_le_mul_of_nonneg_right ht (add_nonneg hx.1 hn)]

end
end E743.GL.Five

-- Diet.lean
namespace E743.GL.Five
open Finset
open scoped Classical
noncomputable section
variable {I V K : Type} [Fintype I] [DecidableEq V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def allows (N : V → Finset I) (S : Finset V) (j : I) := ∀ v ∈ S, j ∈ N v
def weight (p : K) (S : Finset V) := (p^S.card)⁻¹

def dietEntry (N : V → Finset I) (p : K) (S : Finset V) (j : I) :=
  if allows N S j then weight p S else 0

omit [DecidableEq V] in
theorem normalize (N : V → Finset I) {p e B : K} (hp : 0 < p) (S : Finset V)
    (diet : |(∑ j, if allows N S j then (1 : K) else 0) -
      (Fintype.card I : K)*p^S.card| ≤ e) (cap : weight p S ≤ B) :
    |(∑ j, dietEntry N p S j) - (Fintype.card I : K)| ≤ e*B := by
  have hn : 0 ≤ weight p S := inv_nonneg.mpr (pow_nonneg hp.le _)
  have h := mul_le_mul diet cap hn ((abs_nonneg _).trans diet)
  rw [← abs_of_nonneg hn, ← abs_mul,sub_mul,
    mul_assoc,show p^S.card * weight p S = 1 from mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),
    mul_one,sum_mul] at h
  simpa [dietEntry] using h

omit [Fintype I] in
/-- Disjointness follows from injectivity and the square colouring. -/
theorem predDisjoint {U : Type} (G : SimpleGraph U) (R : I ↪ U) (f : U ↪ V)
    (sq : ∀ i j, j ≠ i → ∀ x, G.Adj (R i) x → ¬G.Adj (R j) x)
    (A : I → Finset U) (ha : ∀ i, ∀ x ∈ A i, G.Adj (R i) x)
    (i j : I) (hji : j ≠ i) : Disjoint ((A i).image f) ((A j).image f) := by
  apply disjoint_left.mpr
  intro _ hx hy
  obtain ⟨x,hn,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hm,h⟩ := mem_image.mp hy
  obtain rfl := f.injective h
  exact sq i j hji _ (ha _ _ hn) (ha _ _ hm)

omit [Fintype I] [LinearOrder K] [IsStrictOrderedRing K] in
theorem productTest (N : V → Finset I) (p : K) (A B : Finset V)
    (dis : Disjoint A B) (j : I) :
    dietEntry N p A j * dietEntry N p B j = dietEntry N p (A ∪ B) j := by
  have hu : allows N (A ∪ B) j ↔ allows N A j ∧ allows N B j := by
    simp [allows,or_imp,forall_and]
  unfold dietEntry
  by_cases a : allows N A j <;> by_cases b : allows N B j <;>
    simp [hu,a,b,weight,card_union_of_disjoint dis,pow_add,mul_comm]

theorem dietRegular (N : V → Finset I) (S : I → Finset V) (d : ℕ)
    {p D r : K} (hp : 0 < p) (hd : 1 ≤ D) (hr : 0 ≤ r)
    (sizes : ∀ i, (S i).card ≤ d)
    (dis : ∀ i j, j ≠ i → Disjoint (S i) (S j))
    (cap : ∀ i, weight p (S i) ≤ D)
    (diet : ∀ A : Finset V, A.card ≤ 2*d →
      |(∑ j, dietEntry N p A j) - (Fintype.card I : K)| ≤ r)
    (col : ∀ j, |(∑ i, dietEntry N p (S i) j) - (Fintype.card I : K)| ≤ r) :
    Regular (matrix (fun i => allows N (S i)) (fun i => weight p (S i))) D r := by
  refine ⟨hd,hr,?_,fun i => diet (S i) (by have := sizes i; omega),col,?_⟩
  · intro i j
    unfold matrix
    split
    · exact ⟨inv_nonneg.mpr (pow_nonneg hp.le _), cap i⟩
    · exact ⟨le_rfl,zero_le_one.trans hd⟩
  · intro i j h
    have he : (S i ∪ S j).card ≤ 2*d := by
      rw [card_union_of_disjoint (dis i j h)]
      have := sizes i
      have := sizes j
      omega
    change |(∑ k, dietEntry N p (S i) k * dietEntry N p (S j) k) - _| ≤ r
    simp_rw [productTest N p _ _ (dis i j h)]
    exact diet _ he

/-- One future neighbour may be tested without pinning the current row.
    Only one more vertex is needed in the common-neighbourhood dietEntry. -/
theorem boundaryCenter (N : V → Finset I) {p r : K} (hp : 0 < p)
    (A : Finset V) (x : V) (hx : x ∉ A)
    (diet : |(∑ j, dietEntry N p (insert x A) j) - (Fintype.card I : K)| ≤ r) :
    |(∑ j ∈ N x, dietEntry N p A j) - p*(Fintype.card I : K)| ≤ p*r := by
  have eq (j : I) : p*dietEntry N p (insert x A) j =
      if j ∈ N x then dietEntry N p A j else 0 := by
    have ht : allows N (insert x A) j ↔ j ∈ N x ∧ allows N A j := by simp [allows]
    have he : p * weight p (insert x A) = weight p A := by
      simp only [weight,card_insert_of_notMem hx,pow_succ,mul_inv_rev]
      rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    by_cases a : j ∈ N x <;> by_cases b : allows N A j <;> simp [dietEntry,ht,a,b,he]
  have h := mul_le_mul_of_nonneg_left diet hp.le
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp,mul_sub,mul_sum] at h
  simp_rw [eq] at h
  simpa only [← sum_filter,filter_mem_eq_inter,univ_inter] using h

/-- Track the already surviving rows with inverse powers of p. Each step
    uses a predictable set of rows. The terminal permutation is allowed at j=0. -/
theorem columnDrift (x z : ℕ → K) (m : ℕ) (D e : K)
    (cap : ∀ j < m, 0 ≤ z (j+1) ∧ z (j+1) ≤ D)
    (p : K) (weights : ∀ j < m, z (j+1)*p = z j)
    (h : ∀ j < m, |x (j+1) - p*x j| ≤ e) :
    |z m*x m - z 0*x 0| ≤ (m : K)*(D*e) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have old := ih (fun j hj => cap j (by omega)) (fun j hj => weights j (by omega))
      (fun j hj => h j (by omega))
    have a := cap m (by omega)
    have step := mul_le_mul a.2 (h m (by omega)) (abs_nonneg _) (a.1.trans a.2)
    rw [← abs_of_nonneg a.1,← abs_mul,mul_sub,
      ← mul_assoc,weights m (by omega)] at step
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((m : K)*(D*e))]
    exact (abs_sub_le _ _ _).trans (add_le_add step old)

end
end E743.GL.Five

-- Columns.lean
namespace E743.GL.Five
open Finset
open scoped Classical
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def probe (A N : Finset I) (i j : I) : K := if i ∈ A ∧ j ∈ N then 1 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem probeCenter (A N : Finset I) (P : I → I → Prop) (b : I → K) :
    centerSum P b (probe A N) = ∑ i ∈ A, ∑ j ∈ N, matrix P b i j := by
  unfold centerSum
  conv_rhs => rw [← univ_inter A,← filter_mem_eq_inter, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ A
  · simp only [probe,hi,true_and,mul_ite,mul_one,mul_zero,if_true]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  · simp [probe,hi]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem probeSplit (A N : Finset I) (σ : Equiv.Perm I) :
    score (probe A N : I → I → K) σ + score (probe A Nᶜ) σ = A.card := by
  unfold score
  rw [← sum_add_distrib]
  have h (i : I) : probe A N i (σ i) + probe A Nᶜ i (σ i) = (if i ∈ A then (1 : K) else 0) := by
    by_cases a : i ∈ A <;> by_cases b : σ i ∈ N <;> simp [probe,a,b]
  simp_rw [h]
  simp

/-- All sets are fixed at the beginning of the current class. For the lower
    tail, use the complementary set of columns and probeSplit. -/
theorem predictableTail (A N : Finset I) {P : I → I → Prop} {b : I → K}
    {D r t p E B U : K} (h : Regular (matrix P b) D r)
    (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, b i ≤ D)
    (ht : t ≤ 1/2) (g : feasible (Fintype.card I) 0 D r t)
    (hE : 0 ≤ E)
    (center : ∀ i ∈ A, (∑ j ∈ N, matrix P b i j) ≤ (Fintype.card I : K)*(p+E))
    (m : ℕ) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (big : (2*(m:K)+1)*5^2 ≤ (beta I D⁻¹ * (Fintype.card I : K))*B) :
    let M : K := Fintype.card I
    ((univ.filter (fun s : State P =>
      (A.card : K)*p + M*(E+t)+U ≤ score (probe A N) s.val)).card : K) * U^(2*m) ≤
      B^m * (Fintype.card (State P) : K) := by
  have hpos : 0 < D := lt_of_lt_of_le zero_lt_one h.hd
  obtain ⟨hr,gap⟩ := guardHall h ht g
  simp only [feasible, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at g
  obtain ⟨_,_,tail⟩ := bijectionLaw g.1 h hb hr gap D⁻¹ (inv_pos.mpr hpos)
    (fun j => by rw [inv_mul_le_iff₀ hpos, mul_one]; exact hd j)
  let M : K := Fintype.card I
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have ha : (A.card : K) ≤ M := by unfold M; exact_mod_cast card_le_univ A
  refine tail (probe A N) (by intro i j; unfold probe; split <;> simp)
    (A.card*p+M*(E+t)) B U m hB hU ?_ big
  rw [probeCenter]
  have hcen := sum_le_card_nsmul A _ _ center
  rw [nsmul_eq_mul] at hcen
  linarith only [hcen,mul_le_mul_of_nonneg_left g.2.2.2 hm,
    mul_le_mul_of_nonneg_right ha (mul_nonneg hm hE)]
end
end E743.GL.Five

-- Wedge.lean
namespace E743.GL.Path
open Finset
open scoped Classical
noncomputable section
variable {V X Ω K : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def wedges (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V × V) :=
  univ.biUnion fun v => (G.neighborFinset v).biUnion fun u =>
    ((G.neighborFinset v).erase u).image fun w => (u,v,w)

theorem wedgeMem (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V) :
    (u,v,w) ∈ wedges G ↔ G.Adj v u ∧ G.Adj v w ∧ w ≠ u := by
  simp [wedges,SimpleGraph.mem_neighborFinset]
  grind

theorem wedgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (deg : ∀ v, G.degree v ≤ d) :
    (wedges G).card ≤ Fintype.card V * (d*(d-1)) := by
  apply card_biUnion_le.trans
  refine le_trans (sum_le_sum (g := fun _ => d*(d-1)) ?_) (by simp)
  intro v _
  apply card_biUnion_le.trans
  refine le_trans (sum_le_sum (g := fun _ => d-1) ?_) ?_
  · intro u hu
    apply card_image_le.trans
    rw [card_erase_of_mem hu,SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (deg v) 1
  · simpa using Nat.mul_le_mul_right (d-1) (deg v)

def hit (G : SimpleGraph V) (f : V → X) (y x : X) : Prop :=
  ∃ v u, G.Adj v u ∧ f v = y ∧ f u = x

def mass (p : Ω → K) (E : Ω → Prop) : K := ∑ o, if E o then p o else 0


theorem witness (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → X)
    (inj : Function.Injective f) {x y z : X} (ne : z ≠ x)
    (h : hit G f y x ∧ hit G f y z) :
    ∃ a ∈ wedges G, f a.1 = x ∧ f a.2.1 = y ∧ f a.2.2 = z := by
  obtain ⟨⟨v,u,hvu,hy,hx⟩,v',w,hvw,hy',hz⟩ := h
  obtain rfl := inj (hy'.trans hy.symm)
  have hwu : w ≠ u := fun e => ne (hz.symm.trans ((congrArg f e).trans hx))
  exact ⟨_,(wedgeMem G u _ w).mpr ⟨hvu,hvw,hwu⟩,hx,hy,hz⟩

theorem removePair (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (deg : ∀ v, G.degree v ≤ d) (f : Ω → V → X) (inj : ∀ o, Function.Injective (f o))
    (p : Ω → K) (hp : ∀ o, 0 ≤ p o) {x y z : X} (ne : z ≠ x)
    {c : K} (hc : 0 ≤ c)
    (trip : ∀ u v w, G.Adj v u → G.Adj v w → w ≠ u →
      mass p (fun o => f o u = x ∧ f o v = y ∧ f o w = z) ≤ c) :
    mass p (fun o => hit G (f o) y x ∧ hit G (f o) y z) ≤
      ((Fintype.card V * (d*(d-1)) : ℕ) : K)*c := by
  let F (a : V × V × V) (o : Ω) := f o a.1 = x ∧ f o a.2.1 = y ∧ f o a.2.2 = z
  refine le_trans (b := ∑ a ∈ wedges G, mass p (F a)) ?_ ?_
  · unfold mass
    rw [sum_comm (s := wedges G)]
    apply sum_le_sum
    intro o _
    have h0 (a : V × V × V) (_ : a ∈ wedges G) : (0 : K) ≤ @ite K (F a o) (Classical.propDecidable _) (p o) 0 := by
      split <;> simp [hp]
    split
    next h =>
      obtain ⟨a,ha,he⟩ := witness G (f o) (inj o) ne h
      have t := single_le_sum h0 ha
      rwa [if_pos (show F a o from he)] at t
    next => exact sum_nonneg h0
  · refine le_trans (sum_le_sum (g := fun _ => c) ?_) ?_
    · rintro ⟨u,v,w⟩ h
      obtain ⟨a,b,e⟩ := (wedgeMem G u v w).mp h
      exact trip u v w a b e
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast wedgeCount G d deg) hc

theorem starFromTriples {J : Type} [Fintype J] [DecidableEq J]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (deg : ∀ v, G.degree v ≤ d)
    (f : Ω → V → X) (inj : ∀ o, Function.Injective (f o)) (p : Ω → K)
    (hp : ∀ o, 0 ≤ p o) (norm : ∑ o, p o = 1)
    (y : X) (x : J ↪ X) (g e c : K) (hc : 0 ≤ c)
    (one : ∀ i, |mass p (fun o => hit G (f o) y (x i)) - g| ≤ e)
    (trip : ∀ i j, j ≠ i → ∀ u v w, G.Adj v u → G.Adj v w → w ≠ u →
      mass p (fun o => f o u = x i ∧ f o v = y ∧ f o w = x j) ≤ c) :
    let D := fun o => univ.filter fun i => hit G (f o) y (x i)
    |(∑ o, p o * (if (D o).card = 0 then 1 else 0)) - (1 - Fintype.card J*g)| ≤
      Fintype.card J*e + Fintype.card J*((Fintype.card J-1 : ℕ) : K)*
        (((Fintype.card V*(d*(d-1)) : ℕ) : K)*c)/2 := by
  intro D
  apply starSurvival p D hp norm g e
  · intro i
    simpa [D,mass] using one i
  · intro i j hji
    refine le_trans (le_of_eq ?_) (removePair G d deg f inj p hp (x.injective.ne hji)
      hc (trip i j hji))
    unfold mass
    apply sum_congr rfl
    intro o _
    by_cases a : hit G (f o) y (x i) <;> by_cases b : hit G (f o) y (x j) <;>
      simp [D,a,b]
end
end E743.GL.Path

-- Trial.lean
namespace E743.GL.Path
open Finset Equiv Five
open scoped Classical
noncomputable section
variable {I Ω V X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
local instance permSpace (J : Type) [Fintype J] [DecidableEq J] : Fintype (Perm J) :=
  Fintype.ofInjective (fun s : Perm J => (s : J → J)) (fun _ _ h => Equiv.ext fun i => congrFun h i)


def unitMass [Fintype I] [DecidableEq I] (i y : I) : K :=
  (∑ σ : Perm I, if σ i = y then (1 : K) else 0) / Fintype.card (Perm I)

theorem unitMarginal [Fintype I] [DecidableEq I] (i y : I) :
    (Fintype.card I : K) * unitMass i y = 1 := by
  let C (j : I) := ∑ σ : Perm I, if σ i = j then (1 : K) else 0
  have eq (j : I) : C y = C j := by
    refine Fintype.sum_equiv (Equiv.mulLeft (swap y j)) _ _ ?_
    intro σ
    change (if σ i = y then (1 : K) else 0) =
      if swap y j (σ i) = j then 1 else 0
    have he : swap y j (σ i) = j ↔ σ i = y := by
      rw [← (swap y j).eq_symm_apply]; simp
    simp only [he]
  have a : (Fintype.card I : K) * C y = Fintype.card (Perm I) := by
    calc
      _ = ∑ _j : I, C y := by simp
      _ = ∑ j : I, C j := sum_congr rfl fun j _ => eq j
      _ = _ := by unfold C; rw [sum_comm]; simp
  change (Fintype.card I : K) * (C y / _) = _
  rw [← mul_div_assoc, a, div_self]
  exact ne_of_gt (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Perm I)))

/-- A terminal has one or two equally likely orientations. Only one coordinate
    of a unit is tested. No product formula for two ends of a pair is assumed. -/
inductive Cell (C : K) : K → Prop
  | miss : Cell C 0
  | terminal {J : Type} [Fintype J] [DecidableEq J] (i y : J) (k : K)
      (hk : 0 < k) (size : 1 ≤ C * (Fintype.card J * k)) :
      Cell C (unitMass i y / k)
  | regular {J : Type} [Fintype J] [DecidableEq J] (P : J → J → Prop) (b : J → K)
      (D r t : K) (i y : J) (reg : Regular (matrix P b) D r)
      (hb : ∀ j, 0 ≤ b j) (bd : ∀ j, b j ≤ D) (ht : t ≤ 1/2)
      (g : feasible (Fintype.card J) 0 D r t)
      (size : 3*D ≤ C * Fintype.card J) : Cell C (chance P i {y})

theorem cellBound {C a : K} (hc : 0 ≤ C) (h : Cell C a) : a ≤ C := by
  cases h with
  | miss => exact hc
  | @terminal J _ _ i y k hk size =>
    have hj : (0 : K) < Fintype.card J := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty J from ⟨i⟩)
    apply (div_le_iff₀ hk).mpr
    apply (mul_le_mul_iff_right₀ hj).mp
    rw [unitMarginal,mul_left_comm]
    exact size
  | @regular J _ _ P b D r t i y reg hb bd ht g size =>
    have hj : (0 : K) < Fintype.card J := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty J from ⟨i⟩)
    apply (mul_le_mul_iff_right₀ hj).mp
    rw [mul_comm _ C]
    exact (cellLaw reg hb bd ht g i y).trans size

/-- w counts compatible, still-live prefixes only. Stopped histories have
    no children. The denominator is the success mass of the whole attempt. -/
structure Trial [Fintype I] [DecidableEq I] (m : ℕ) (T : Finset ℕ) (C a : K)
    (w p : ℕ → I → K) (bad : ℕ → Finset I) (s : K) : Prop where
  start : ∑ i, w 0 i = 1
  nonneg : ∀ j i, 0 ≤ w j i
  bound : ∀ j < m, ∀ i ∉ bad j, j ∈ T → Cell C (p j i)
  other : ∀ j < m, ∀ i ∉ bad j, j ∉ T → p j i ≤ 1
  step : ∀ j < m, ∑ i, w (j+1) i = ∑ i ∈ (bad j)ᶜ, w j i * p j i
  survive : 1/2 ≤ s
  accepted : a = (∑ i, w m i)/s

theorem trialBound [Fintype I] [DecidableEq I] {m : ℕ} {T : Finset ℕ} {C a s : K}
    {w p : ℕ → I → K} {bad : ℕ → Finset I} (h : Trial m T C a w p bad s)
    (hc : 0 ≤ C) (ht : T ⊆ range m) : a ≤ 2*C^T.card := by
  let L (j : ℕ) : K := if j ∈ T then C else 1
  have b (j : ℕ) (hj : j < m) :
      (∑ i, w (j+1) i) ≤ L j * ∑ i, w j i := by
    have hn : 0 ≤ L j := by unfold L; split <;> simp [hc]
    rw [h.step j hj,mul_comm]
    refine le_trans (b := (∑ i ∈ (bad j)ᶜ, w j i)*L j) ?_
      (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => h.nonneg j i)) hn)
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h.nonneg j i)
    unfold L
    split
    next e => exact cellBound hc (h.bound j hj i (mem_compl.mp hi) e)
    next e => exact h.other j hj i (mem_compl.mp hi) e
  have est (n : ℕ) (hn : n ≤ m) : (∑ i, w n i) ≤ ∏ j ∈ range n, L j := by
    induction n with
    | zero => simp [h.start]
    | succ n ih =>
      rw [prod_range_succ,mul_comm]
      exact (b n hn).trans (mul_le_mul_of_nonneg_left (ih (by omega))
        (by unfold L; split <;> simp [hc]))
  have he := est m le_rfl
  unfold L at he
  rw [prod_ite_mem,inter_eq_right.mpr ht,prod_const] at he
  rw [h.accepted]
  have hs := h.survive
  apply (div_le_iff₀ (show 0 < s by linarith)).mpr
  linarith only [he,mul_le_mul_of_nonneg_left hs (pow_nonneg hc T.card)]

/-- The three marked stages need not be consecutive or in path order. -/
theorem threeCells [Fintype I] [DecidableEq I] {m i j k : ℕ} {C a s : K}
    {w p : ℕ → I → K} {bad : ℕ → Finset I}
    (h : Trial m {i,j,k} C a w p bad s) (hc : 0 ≤ C)
    (hi : i < m) (hj : j < m) (hk : k < m)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : a ≤ 2*C^3 := by
  have t := trialBound h hc (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> simp [hi,hj,hk])
  simpa [hij,hik,hjk] using t

end
end E743.GL.Path

-- Edge.lean
namespace E743.GL.Path
open Finset Five
open scoped Classical
noncomputable section
variable {I V K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem relativeTest {s w z t δ : K} (hw : 0 ≤ w) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (ht : 0 ≤ t) (half : t ≤ 1/2) (hδ : δ ≤ 1)
    (hsw : |s-w| ≤ t*(s+w)) (hsz : |s-z| ≤ δ*z) :
    |w-z| ≤ (8*t+δ)*z := by
  have a := (abs_le.mp hsw).1
  have hw3 : w ≤ 3*s := by linarith only [a,mul_le_mul_of_nonneg_right half (add_nonneg hs hw)]
  have hs2 : s ≤ 2*z := by linarith only [(abs_le.mp hsz).2,mul_le_mul_of_nonneg_right hδ hz]
  have hh : s+w ≤ 8*z := by linarith
  rw [abs_sub_comm s w] at hsw
  refine (abs_sub_le w s z).trans ?_
  linarith only [hsw,hsz,mul_le_mul_of_nonneg_left hh ht]

theorem matrixInterval [Fintype I] [DecidableEq I] {P : I → I → Prop} {b : I → K}
    {D r t δ z : K} (h : Regular (matrix P b) D r)
    (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, b i ≤ D)
    (ht : t ≤ 1/2) (g : feasible (Fintype.card I) 0 D r t)
    (i : I) (A : Finset I) (hz : 0 ≤ z) (hδ : δ ≤ 1)
    (center : |(∑ y ∈ A, matrix P b i y) - (Fintype.card I : K)*z| ≤
      δ*((Fintype.card I : K)*z)) :
    |chance P i A - z| ≤ (8*t+δ)*z := by
  have hm : (0 : K) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
  have hw : (0 : K) ≤ chance P i A := by
    unfold chance
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> simp) (Nat.cast_nonneg _)
  have ht0 : 0 ≤ t := le_trans g.2.1 g.2.2.1
  have hh := relativeTest (mul_nonneg hm.le hw) (sum_nonneg fun j _ => (h.cap i j).1)
    (mul_nonneg hm.le hz) ht0 ht hδ (testLaw h hb hd ht g i A).2 center
  rw [← mul_sub,abs_mul,abs_of_pos hm,mul_left_comm (8*t+δ)] at hh
  exact (mul_le_mul_iff_right₀ hm).mp hh

/-- A factor for a frontier vertex only asks for adjacency to one later label.
    This is the crucial simplification compared with summing an ancestral closure. -/
theorem frontier [Fintype I] [DecidableEq I] [DecidableEq V]
    (N : V → Finset I) (S : I → Finset V)
    {p D r t δ : K} (hp : 0 < p)
    (reg : Regular (matrix (fun i => allows N (S i)) (fun i => weight p (S i))) D r)
    (hd : ∀ i, weight p (S i) ≤ D)
    (ht : t ≤ 1/2) (g : feasible (Fintype.card I) 0 D r t)
    (i : I) (x : V) (hx : x ∉ S i) (hδ : δ ≤ 1)
    (diet : |(∑ j, dietEntry N p (insert x (S i)) j) - (Fintype.card I : K)| ≤
      δ*(Fintype.card I : K)) :
    |chance (fun i => allows N (S i)) i (N x) - p| ≤ (8*t+δ)*p := by
  refine matrixInterval (z := p) (δ := δ) reg (fun j => inv_nonneg.mpr (pow_nonneg hp.le _)) hd ht g i (N x) hp.le hδ ?_
  have h := boundaryCenter N hp _ x hx diet
  rw [mul_left_comm p δ, mul_comm p (Fintype.card I : K)] at h
  exact h

/-- A pinned endpoint. Its earlier neighbours have already passed their tests. -/
theorem pinInterval [Fintype I] [DecidableEq I] {P : I → I → Prop} {b : I → K}
    {D r t : K} (h : Regular (matrix P b) D r) (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, b i ≤ D)
    (ht : t ≤ 1/2) (g : feasible (Fintype.card I) 0 D r t)
    (i y : I) (legal : P i y) :
    |chance P i {y} - b i/Fintype.card I| ≤ (8*t)*(b i/Fintype.card I) := by
  have hm : (0 : K) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
  rw [← add_zero (8*t)]
  apply matrixInterval h hb hd ht g i {y} (div_nonneg (hb i) hm.le) zero_le_one
  rw [sum_singleton,mul_div_cancel₀ _ hm.ne']
  simp [matrix,legal]

def edgePrice (u v : ℕ) (B : Finset ℕ) (p M L : K) (a b j : ℕ) : K :=
  (if j = u then (p^a)⁻¹/M else 1) * (if j = v then (p^b)⁻¹/L else 1) *
    (if j ∈ B then p else 1)

theorem cancelBoundary {m u v a b : ℕ} {B : Finset ℕ} {p : K} (M L : K)
    (hp : 0 < p) (hu : u < m) (hv : v < m) (sub : B ⊆ range m)
    (count : B.card + 1 = a+b) :
    (∏ j ∈ range m, edgePrice u v B p M L a b j) = p⁻¹/M/L := by
  simp only [edgePrice,prod_mul_distrib,prod_ite_eq',mem_range,if_pos hu,if_pos hv,
    prod_ite_mem,inter_eq_right.mpr sub,prod_const]
  have eq : (p^a)⁻¹*(p^b)⁻¹*p^B.card = p⁻¹ := by
    rw [← mul_inv,← pow_add,← count,pow_succ,mul_inv_rev,mul_assoc,inv_mul_cancel₀
      (pow_ne_zero _ hp.ne'),mul_one]
  simp only [div_eq_mul_inv]
  rw [← eq]
  ring1

theorem successFloor (s b : ℕ → K) (m : ℕ) (start : s 0 = 1)
    (step : ∀ j < m, s j - s (j+1) ≤ b j)
    (small : (∑ j ∈ range m, b j) ≤ 1/2) : 1/2 ≤ s m := by
  have h := sum_le_sum (s := range m) fun j hj => step j (mem_range.mp hj)
  rw [sum_range_sub',start] at h
  linarith

theorem edgeInterval [Fintype I] [DecidableEq I]
    (w q : ℕ → I → K) (bad : ℕ → Finset I) (f : ℕ → K)
    {m u v a b : ℕ} {B : Finset ℕ} {p M L η s : K}
    (hp : 0 < p) (hu : u < m) (hv : v < m) (sub : B ⊆ range m)
    (count : B.card + 1 = a+b)
    (init : ∑ i, w 0 i = 1) (hw : ∀ j i, 0 ≤ w j i)
    (step : ∀ j < m, ∑ i, w (j+1) i = ∑ i ∈ (bad j)ᶜ, w j i * q j i)
    (hb : ∀ j < m, ∑ i ∈ bad j, w j i ≤ f j)
    (hs : ∑ i, w m i ≤ s) (survive : 1/2 ≤ s) (up : s ≤ 1)
    (fail : 1-s ≤ ∑ j ∈ range m, f j)
    (pr : ℕ → K) (hpr : pr = edgePrice u v B p M L a b)
    (rangePr : ∀ j < m, 0 ≤ (1-η)*pr j ∧ (1-η)*pr j ≤ 1 ∧ 0 ≤ (1+η)*pr j)
    (localLaw : ∀ j < m, ∀ i ∉ bad j, |q j i - pr j| ≤ η*pr j) :
    let A := (∑ i, w m i)/s
    let E := ∑ j ∈ range m, f j
    (1-η)^m*(p⁻¹/M/L) - E ≤ A ∧ A ≤ (1+η)^m*(p⁻¹/M/L) + E := by
  have h := exposedLaw w q bad (fun j => (1-η)*pr j) (fun j => (1+η)*pr j) f m s _
    init hw (fun j hj => ⟨(rangePr j hj).1,(rangePr j hj).2.1,(rangePr j hj).2.2,
      (sum_nonneg fun i _ => hw j i).trans (hb j hj)⟩) hb
    (by intro j hj i hi; obtain ⟨x,y⟩ := abs_le.mp (localLaw j hj i hi); constructor <;> linarith)
    step hs (by linarith) up fail
  simpa only [prod_mul_distrib,prod_const,card_range,hpr,cancelBoundary M L hp hu hv sub count] using h

end
end E743.GL.Path

-- Chain.lean
namespace E743.GL.Path
open Finset
open scoped Classical
noncomputable section
variable {V X Ω I J K : Type} [Fintype V] [DecidableEq V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Proper on the square. The extra condition excludes equal colours on
    walks of length three, including triangles. It holds for cube colours of forests. -/
structure Square (G : SimpleGraph V) (c : V → ℕ) : Prop where
  adj : ∀ {x y}, G.Adj x y → c x ≠ c y
  two : ∀ {x y z}, G.Adj x y → G.Adj x z → z ≠ y → c y ≠ c z

def predRows (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (v : V) :=
  (G.neighborFinset v).filter fun x => c x < c v

def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (u v : V) :=
  (predRows G c u).image c ∪ ((predRows G c v).erase u).image c

theorem boundaryCount (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ)
    (sq : Square G c) (cube : ∀ x u v y, G.Adj u x → G.Adj u v → G.Adj v y → c x ≠ c y)
    (u v : V) (huv : G.Adj u v) (lt : c u < c v) :
    let B := boundary G c u v
    B.card+1 = (predRows G c u).card+(predRows G c v).card ∧ c u ∉ B ∧ c v ∉ B := by
  have near (t x : V) (h : x ∈ predRows G c t) : G.Adj t x :=
    (G.mem_neighborFinset _ _).mp (mem_filter.mp h).1
  have hinj (t : V) : Set.InjOn c (predRows G c t : Set V) := by
    intro x hx y hy he
    by_contra h
    exact sq.two (near t x hx) (near t y hy) (Ne.symm h) he
  have dis : Disjoint ((predRows G c u).image c) (((predRows G c v).erase u).image c) := by
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨y,hy,eq⟩ := mem_image.mp hk'
    exact cube x u v y (near u x hx) huv (near v y (mem_erase.mp hy).2) eq.symm
  have hu : u ∈ predRows G c v := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr huv.symm,lt⟩
  dsimp only [boundary]
  constructor
  · rw [card_union_of_disjoint dis,card_image_of_injOn (hinj u),
      card_image_of_injOn ((hinj v).mono (show ↑((predRows G c v).erase u) ⊆
        (predRows G c v : Set V) from fun _ h => (mem_erase.mp h).2)),card_erase_of_mem hu]
    have := card_pos.mpr ⟨u,hu⟩
    omega
  · constructor
    · intro e
      rcases mem_union.mp e with he|he
      · obtain ⟨x,hx,eq⟩ := mem_image.mp he
        exact (mem_filter.mp hx).2.ne eq
      · obtain ⟨x,hx,eq⟩ := mem_image.mp he
        exact (mem_erase.mp hx).1 (hinj v (mem_erase.mp hx).2 hu eq)
    · intro e
      rcases mem_union.mp e with he|he
      · obtain ⟨x,hx,eq⟩ := mem_image.mp he
        exact (lt_trans (mem_filter.mp hx).2 lt).ne eq
      · obtain ⟨x,hx,eq⟩ := mem_image.mp he
        exact (mem_filter.mp (mem_erase.mp hx).2).2.ne eq

theorem starFromTrials [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype J] [DecidableEq J]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (deg : ∀ v, G.degree v ≤ d)
    (f : Ω → V → X) (inj : ∀ o, Function.Injective (f o)) (p : Ω → K)
    (hp : ∀ o, 0 ≤ p o) (norm : ∑ o, p o = 1)
    (y : X) (x : J ↪ X) (g e C : K) (hc : 0 ≤ C)
    (one : ∀ i, |mass p (fun o => hit G (f o) y (x i)) - g| ≤ e)
    (c : V → ℕ) (m : ℕ) (sq : Square G c) (rangeC : ∀ u, c u < m)
    (laws : ∀ i j, j ≠ i → ∀ u v w, G.Adj v u → G.Adj v w → w ≠ u →
      ∃ (a b : ℕ → I → K) (bad : ℕ → Finset I) (s : K),
      Trial m {c u,c v,c w} C
        (mass p (fun o => f o u = x i ∧ f o v = y ∧ f o w = x j)) a b bad s) :
    let D := fun o => univ.filter fun i => hit G (f o) y (x i)
    |(∑ o, p o * (if (D o).card = 0 then 1 else 0)) - (1 - Fintype.card J*g)| ≤
      Fintype.card J*e + Fintype.card J*((Fintype.card J-1 : ℕ) : K)*
        (((Fintype.card V*(d*(d-1)) : ℕ) : K)*(2*C^3))/2 := by
  apply starFromTriples G d deg f inj p hp norm y x g e (2*C^3) (by positivity) one
  intro i j hij u v w huv hvw hwu
  obtain ⟨a,b,bad,s,h⟩ := laws i j hij u v w huv hvw hwu
  exact threeCells h hc (rangeC _) (rangeC _) (rangeC _) (sq.adj huv.symm)
    (sq.two huv hvw hwu) (sq.adj hvw)

end
end E743.GL.Path

-- Delete.lean
namespace E743.GL.Path
open Finset
open scoped Classical
noncomputable section
variable {V X K Ω : Type} [Fintype V] [Fintype Ω]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def arcs (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (univ : Finset (V × V)).filter fun a => G.Adj a.1 a.2

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem exactRemoval (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Ω → V → X) (inj : ∀ o, Function.Injective (f o)) (p : Ω → K) (y x : X) :
    mass p (fun o => hit G (f o) y x) =
      ∑ a ∈ arcs G, mass p (fun o => f o a.1 = y ∧ f o a.2 = x) := by
  classical
  unfold mass
  rw [sum_comm (s := arcs G)]
  apply sum_congr rfl
  intro o _
  by_cases h : hit G (f o) y x
  · rw [if_pos h]
    obtain ⟨v,u,a,hy,hx⟩ := h
    rw [sum_eq_single_of_mem (v,u) (by simp [arcs,a])]
    · simp [hy,hx]
    · rintro ⟨b,c⟩ _ hne
      exact if_neg fun e => hne (Prod.ext (inj o (e.1.trans hy.symm)) (inj o (e.2.trans hx.symm)))
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro a ha
    exact if_neg fun e => h ⟨_,_,(mem_filter.mp ha).2,e.1,e.2⟩

theorem removalError (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Ω → V → X) (inj : ∀ o, Function.Injective (f o)) (p : Ω → K) (y x : X)
    (q e γ : K)
    (one : ∀ v u, G.Adj v u → |mass p (fun o => f o v = y ∧ f o u = x) - q| ≤ e) :
    |mass p (fun o => hit G (f o) y x) - γ| ≤
      (arcs G).card*e + |(arcs G).card*q - γ| := by
  rw [exactRemoval G f inj]
  apply (abs_sub_le _ _ _).trans
  refine add_le_add ?_ le_rfl
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun a ha => one _ _ (mem_filter.mp ha).2

theorem starFull [DecidableEq V] {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (deg : ∀ v, G.degree v ≤ d)
    (f : Ω → V → X) (inj : ∀ o, Function.Injective (f o)) (p : Ω → K)
    (hp : ∀ o, 0 ≤ p o) (norm : ∑ o, p o = 1)
    (y : X) (x : J ↪ X) (g q e C : K) (hc : 0 ≤ C)
    (one : ∀ i v u, G.Adj v u → |mass p (fun o => f o v = y ∧ f o u = x i) - q| ≤ e)
    (c : V → ℕ) (m : ℕ) (sq : Square G c) (rangeC : ∀ u, c u < m)
    (laws : ∀ i j, j ≠ i → ∀ u v w, G.Adj v u → G.Adj v w → w ≠ u →
      ∃ (a b : ℕ → I → K) (bad : ℕ → Finset I) (s : K),
      Trial m {c u,c v,c w} C
        (mass p (fun o => f o u = x i ∧ f o v = y ∧ f o w = x j)) a b bad s) :
    let D := fun o => univ.filter fun i => hit G (f o) y (x i)
    |(∑ o, p o * (if (D o).card = 0 then 1 else 0)) - (1 - Fintype.card J*g)| ≤
      Fintype.card J*((arcs G).card*e+|(arcs G).card*q-g|) +
      Fintype.card J*((Fintype.card J-1 : ℕ) : K)*
        (((Fintype.card V*(d*(d-1)) : ℕ) : K)*(2*C^3))/2 :=
  starFromTrials G d deg f inj p hp norm y x g _ C hc
    (fun i => removalError G f inj p y (x i) q e g (one i)) c m sq rangeC laws

end
end E743.GL.Path

-- Fibers.lean
namespace E743.GL.Path
open Finset
open scoped Classical
noncomputable section
variable {Ω I K : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def partMass (μ : Ω → K) (H : ℕ → Ω → I) (A : ℕ → Finset Ω) (j : ℕ) (i : I) :=
  ∑ o ∈ (A j).filter (fun o => H j o = i), μ o

def kernel (μ : Ω → K) (H : ℕ → Ω → I) (A : ℕ → Finset Ω) (j : ℕ) (i : I) :=
  (∑ o ∈ (A (j+1)).filter (fun o => H j o = i), μ o) / partMass μ H A j i

omit [Fintype Ω] [Fintype I] in
theorem conditionalMass (μ : Ω → K) (H : ℕ → Ω → I) (A : ℕ → Finset Ω)
    (hμ : ∀ o, 0 ≤ μ o) (j : ℕ) (sub : A (j+1) ⊆ A j) (i : I) :
    kernel μ H A j i ≤ 1 ∧
    partMass μ H A j i * kernel μ H A j i =
      ∑ o ∈ (A (j+1)).filter (fun o => H j o = i), μ o := by
  let c := ∑ o ∈ (A (j+1)).filter (fun o => H j o = i), μ o
  have hn : 0 ≤ c := sum_nonneg fun o _ => hμ o
  have le : c ≤ partMass μ H A j i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub) (fun o _ _ => hμ o)
  change c / _ ≤ _ ∧ _ * (c / _) = c
  rcases (hn.trans le).eq_or_lt with e|e
  · have e' := le_antisymm (le.trans e.ge) hn
    simp [e',e.symm]
  · exact ⟨(div_le_iff₀ e).mpr (by simpa using le),mul_div_cancel₀ _ e.ne'⟩

omit [Fintype Ω] in
theorem partitionStep (μ : Ω → K) (H : ℕ → Ω → I) (A : ℕ → Finset Ω)
    (hμ : ∀ o, 0 ≤ μ o) (j : ℕ) (sub : A (j+1) ⊆ A j)
    (bad : Finset I) (stop : ∀ o ∈ A (j+1), H j o ∉ bad) :
    ∑ i, partMass μ H A (j+1) i = ∑ i ∈ badᶜ, partMass μ H A j i * kernel μ H A j i := by
  simp_rw [(fun i => (conditionalMass μ H A hμ j sub i).2)]
  have h : ∀ o ∈ A (j+1), H j o ∈ badᶜ := fun o ho => mem_compl.mpr (stop o ho)
  exact (sum_fiberwise _ (H (j+1)) μ).trans (sum_fiberwise_of_maps_to h μ).symm

/-- The denominator refers to all successful attempts, including those that
    miss the queried images. A only records the compatible ones. -/
theorem fromFibers (μ : Ω → K) (H : ℕ → Ω → I) (A : ℕ → Finset Ω)
    (bad : ℕ → Finset I) (m : ℕ) (T : Finset ℕ) (C : K)
    (hμ : ∀ o, 0 ≤ μ o) (norm : ∑ o, μ o = 1) (init : A 0 = univ)
    (sub : ∀ j < m, A (j+1) ⊆ A j)
    (stop : ∀ j < m, ∀ o ∈ A (j+1), H j o ∉ bad j)
    (cell : ∀ j < m, ∀ i ∉ bad j, j ∈ T → Cell C (kernel μ H A j i))
    (live : ℕ → Finset Ω) (b : ℕ → K) (start : live 0 = univ)
    (loss : ∀ j < m, (∑ o ∈ live j, μ o) - (∑ o ∈ live (j+1), μ o) ≤ b j)
    (small : (∑ j ∈ range m, b j) ≤ 1/2) (incl : A m ⊆ live m) :
    Trial m T C ((∑ o ∈ A m, μ o)/(∑ o ∈ live m, μ o))
      (partMass μ H A) (kernel μ H A) bad (∑ o ∈ live m, μ o) ∧
    (∑ o ∈ A m, μ o) ≤ ∑ o ∈ live m, μ o := by
  refine ⟨⟨?_,fun j i => sum_nonneg fun o _ => hμ o,cell,
    fun j hj i _ _ => (conditionalMass μ H A hμ j (sub j hj) i).1,
    fun j hj => partitionStep μ H A hμ j (sub j hj) (bad j) (stop j hj),
    successFloor (fun j => ∑ o ∈ live j, μ o) b m (by rw [start,norm]) loss small,?_⟩,
    sum_le_sum_of_subset_of_nonneg incl (fun o _ _ => hμ o)⟩
  · unfold partMass
    rw [sum_fiberwise,init,norm]
  · unfold partMass
    rw [sum_fiberwise]

omit [Fintype Ω] in
/-- The local ratio used in a compatible fiber comes from an actual
    uniform draw. All continuations of each state are summed before testing. -/
theorem uniformTest {J : Type} [Fintype J] [DecidableEq J] (μ : Ω → K) (S : Finset Ω)
    (draw : Ω → J) (B : Finset J) (pos : 0 < ∑ o ∈ S, μ o)
    (uniform : ∀ j, (∑ o ∈ S.filter (fun o => draw o = j), μ o) =
      (∑ o ∈ S, μ o)/Fintype.card J) :
    (∑ o ∈ S.filter (fun o => draw o ∈ B), μ o)/(∑ o ∈ S, μ o) =
      (B.card : K)/Fintype.card J := by
  let F := S.filter fun o => draw o ∈ B
  have eq : ∀ o ∈ F, draw o ∈ B := fun o ho => (mem_filter.mp ho).2
  have hf (j : J) (hj : j ∈ B) : F.filter (fun o => draw o = j) = S.filter (fun o => draw o = j) := by
    ext o
    simp only [F,mem_filter]
    grind
  have hs : (∑ o ∈ F, μ o) = ∑ _j ∈ B, (∑ o ∈ S, μ o)/Fintype.card J := by
    rw [← sum_fiberwise_of_maps_to eq μ]
    exact sum_congr rfl fun j hj => by rw [hf j hj,uniform]
  rw [sum_const,nsmul_eq_mul] at hs
  change (∑ o ∈ F, μ o)/_ = _
  rw [hs,div_eq_iff pos.ne']
  simp only [div_eq_mul_inv]
  ring1

end
end E743.GL.Path
