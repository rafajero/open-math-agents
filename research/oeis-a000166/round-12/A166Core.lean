import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Eval

namespace A000166

theorem recurrence_mod (q j : ℕ) :
    (numDerangements (j + 1) : ZMod q) =
      ((j : ZMod q) + 1) * (numDerangements j : ZMod q) - (-1 : ZMod q) ^ j := by
  have h := congrArg (fun z : ℤ => (z : ZMod q)) (numDerangements_succ j)
  push_cast at h
  exact h

/-- Um deslocamento múltiplo de q altera o resíduo apenas pelo sinal. -/
theorem transfer (q d : ℕ) (hq : q ∣ d) (s : ℕ) :
    (numDerangements (d + s) : ZMod q) =
      (-1 : ZMod q) ^ d * (numDerangements s : ZMod q) := by
  have hd : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).2 hq
  induction s with
  | zero =>
    simp only [Nat.add_zero, numDerangements_zero, Nat.cast_one, mul_one]
    cases d with
    | zero => simp
    | succ j =>
      rw [recurrence_mod q j, pow_succ]
      rw [Nat.cast_succ] at hd
      rw [hd]
      ring
  | succ s ih =>
    rw [← Nat.add_assoc, recurrence_mod q (d + s), recurrence_mod q s, ih]
    rw [Nat.cast_add, hd, zero_add, pow_add]
    ring


def residue (q : ℕ) : ℕ → ZMod q
  | 0 => 1
  | j + 1 => ((j : ZMod q) + 1) * residue q j - (-1 : ZMod q) ^ j

theorem residue_correct (q j : ℕ) :
    (numDerangements j : ZMod q) = residue q j := by
  induction j with
  | zero => simp [residue]
  | succ j ih => rw [recurrence_mod, ih, residue]

def cofactor (j : ℕ) := numDerangements j + numDerangements (j + 1)

theorem cofactor_test (q d r : ℕ) (h : q ∣ d) :
    q ∣ cofactor (d + r) ↔ residue q r + residue q (r + 1) = 0 := by
  rw [← ZMod.natCast_eq_zero_iff, cofactor, Nat.cast_add, Nat.add_assoc,
    transfer q d h r, transfer q d h (r + 1), ← mul_add,
    (isUnit_one.neg.pow d).mul_right_eq_zero, residue_correct, residue_correct]

theorem valuation_of_exact_dvd {p c e : ℕ} (hp : p.Prime)
    (low : p ^ e ∣ c) (high : ¬p ^ (e + 1) ∣ c) : c.factorization p = e := by
  have hc : c ≠ 0 := fun h => high (h ▸ dvd_zero _)
  have hlo := (hp.pow_dvd_iff_le_factorization hc).1 low
  have hhi := mt (hp.pow_dvd_iff_le_factorization hc).2 high
  omega

theorem shifted_valuation (p e d r : ℕ) (hp : p.Prime) (hd : p ^ (e + 1) ∣ d)
    (lo : residue (p ^ e) r + residue (p ^ e) (r + 1) = 0)
    (hi : residue (p ^ (e + 1)) r + residue (p ^ (e + 1)) (r + 1) ≠ 0) :
    (numDerangements (d + r + 2)).factorization p = (d + r + 1).factorization p + e := by
  have low : p ^ e ∣ cofactor (d + r) :=
    (cofactor_test _ d r ((pow_dvd_pow p (Nat.le_succ e)).trans hd)).2 lo
  have high : ¬p ^ (e + 1) ∣ cofactor (d + r) := fun h => hi ((cofactor_test _ d r hd).1 h)
  have hpos : cofactor (d + r) ≠ 0 := fun h => high (h ▸ dvd_zero _)
  have hv := valuation_of_exact_dvd hp low high
  rw [numDerangements_add_two]
  change ((d + r + 1) * cofactor (d + r)).factorization p = _
  simp [Nat.factorization_mul (Nat.succ_ne_zero _) hpos, hv]

/-- Se 27 divide n−1, a multiplicidade de 3 em D(n) excede em dois a de n−1. -/
theorem valuation_three (n : ℕ) (hn : 1 < n) (h : 27 ∣ n - 1) :
    (numDerangements n).factorization 3 = (n - 1).factorization 3 + 2 := by
  obtain ⟨j,hj⟩ := h
  cases j with
  | zero => omega
  | succ m =>
    have hindex : n = 27 * m + 26 + 2 := by omega
    rw [hindex]
    exact shifted_valuation 3 2 (27 * m) 26 (by decide) (dvd_mul_right 27 m) (by decide) (by decide)

set_option maxRecDepth 4096 in
/-- Se 121 divide n−1, a multiplicidade de 11 em D(n) excede em um a de n−1. -/
theorem valuation_eleven (n : ℕ) (hn : 1 < n) (h : 121 ∣ n - 1) :
    (numDerangements n).factorization 11 = (n - 1).factorization 11 + 1 := by
  obtain ⟨j,hj⟩ := h
  cases j with
  | zero => omega
  | succ m =>
    have hindex : n = 121 * m + 120 + 2 := by omega
    rw [hindex]
    exact shifted_valuation 11 1 (121 * m) 120 (by decide) (dvd_mul_right 121 m) (by decide) (by decide)


/-- Um expoente de uma potência divide todas as multiplicidades de seus fatores primos. -/
theorem exponent_dvd_valuation (n a k p : ℕ) (h : numDerangements n = a ^ k) :
    k ∣ (numDerangements n).factorization p := by
  exact ⟨a.factorization p, by simp [h, Nat.factorization_pow]⟩


def signedValue (q n : ℕ) : ZMod q := (-1) ^ n * (numDerangements n : ZMod q)

theorem signed_succ (q n : ℕ) :
    signedValue q (n + 1) = 1 - ((n : ZMod q) + 1) * signedValue q n := by
  rw [signedValue, recurrence_mod, pow_succ, signedValue]
  rcases neg_one_pow_eq_or (ZMod q) n with h | h <;> rw [h] <;> ring


theorem signed_period (q n : ℕ) : signedValue q n = signedValue q (n % q) := by
  let d := q * (n / q)
  let r := n % q
  have hn : d + r = n := Nat.div_add_mod n q
  calc
    signedValue q n = signedValue q (d + r) := congrArg _ hn.symm
    _ = signedValue q r := by
      simp only [signedValue, pow_add, transfer q d (dvd_mul_right _ _) r]
      rcases neg_one_pow_eq_or (ZMod q) d with h | h <;> rw [h] <;> ring


def signedRem (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | j + 1 => (1 + q - ((j + 1) * signedRem q j) % q) % q

theorem signedRem_correct (q j : ℕ) (hq : 0 < q) :
    (signedRem q j : ZMod q) = signedValue q j := by
  induction j with
  | zero => simp [signedRem, signedValue, ZMod.natCast_mod]
  | succ j ih =>
    have hlt := Nat.mod_lt ((j + 1) * signedRem q j) hq
    simp only [signedRem, ZMod.natCast_mod, Nat.cast_sub (by omega :
      ((j + 1) * signedRem q j) % q ≤ 1 + q), Nat.cast_add, Nat.cast_one,
      ZMod.natCast_self, add_zero, Nat.cast_mul, ih, signed_succ]


/-- O deslocamento n−5, para n par maior que 5, elimina cinco classes
módulo 11. A tabela usa a periodicidade de Jacobi no denominador. -/
theorem offset_five_classes (n a : ℕ) (hn : 5 < n) (he : Even n)
    (h : numDerangements n = a ^ 2) : n % 11 ∉ [0, 1, 2, 4, 7] := by
  intro hbad
  let m := n - 5
  have hm : Odd m := by
    have h2 := Nat.even_iff.mp he
    apply Nat.odd_iff.mpr
    dsimp [m]; omega
  have hs := transfer m m (dvd_refl m) 5
  rw [show m + 5 = n by dsimp [m]; omega, h, Nat.cast_pow, hm.neg_one_pow, neg_one_mul] at hs
  have hj : jacobiSym (-44) m = -1 := by
    rw [jacobiSym.mod_right _ hm]
    change jacobiSym (-44) (m % 176) = -1
    have table : ∀ r : Fin 176, r.val % 2 = 1 → (r.val + 5) % 11 ∈ [0, 1, 2, 4, 7] →
        jacobiSym (-44) r = -1 := by decide +kernel
    apply table ⟨m % 176, Nat.mod_lt _ (by decide)⟩
    · change (m % 176) % 2 = 1
      rw [Nat.mod_mod_of_dvd m (by decide : 2 ∣ 176)]
      exact Nat.odd_iff.mp hm
    · change (m % 176 + 5) % 11 ∈ _
      have eq : (m % 176 + 5) % 11 = n % 11 := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd m (by decide : 11 ∣ 176), ← Nat.add_mod]
        congr 1
        dsimp [m]; omega
      rwa [eq]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨(a : ZMod m), ?_⟩
  have hd : numDerangements 5 = 44 := by decide
  simpa only [hd, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, ← sq] using hs.symm

/-- Confere uma tabela de resíduos em uma passagem pela recorrência de F.
O inteiro squares contém os quadrados módulo q, e row registra os índices
que ainda admitem um quadrado. Ambas as inclusões usadas são verificadas. -/
def scanSquareRow (q squares row : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len + 1, j, x => (!squares.testBit x || row.testBit j) &&
      scanSquareRow q squares row len (j + 1) ((1 + q - ((j + 1) * x) % q) % q)

theorem scanSquareRow_member (q squares row len j r : ℕ)
    (hs : scanSquareRow q squares row len j (signedRem q j) = true)
    (hlo : j ≤ r) (hhi : r < j + len) (hx : squares.testBit (signedRem q r) = true) :
    row.testBit r = true := by
  induction len generalizing j with
  | zero => omega
  | succ len ih =>
    simp only [scanSquareRow, Bool.and_eq_true] at hs
    by_cases eq : j = r
    · subst r
      simpa only [hx, Bool.not_true, Bool.false_or] using hs.1
    · exact ih (j + 1) hs.2 (by omega) (by omega)

def checkedSquareRow (q squares row : ℕ) : Bool :=
  (List.range q).all (fun z => squares.testBit (z ^ 2 % q)) &&
    scanSquareRow q squares row q 0 (1 % q)

theorem checkedSquareRow_sound (q squares row n a : ℕ) (hq : 0 < q)
    (hv : checkedSquareRow q squares row = true) (he : Even n) (hs : numDerangements n = a ^ 2) :
    row.testBit (n % q) = true := by
  simp only [checkedSquareRow, Bool.and_eq_true] at hv
  have hx := signedRem_correct q (n % q) hq
  rw [← signed_period, signedValue, he.neg_one_pow, one_mul, hs] at hx
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hx
  have hlt (r : ℕ) : signedRem q r < q := by cases r <;> exact Nat.mod_lt _ hq
  rw [Nat.mod_eq_of_lt (hlt _), Nat.pow_mod] at hmod
  apply scanSquareRow_member q squares row q 0 (n % q) hv.2 (by omega) (by simpa using Nat.mod_lt n hq)
  rw [hmod]
  exact List.all_eq_true.mp hv.1 (a % q) (List.mem_range.mpr (Nat.mod_lt _ hq))

/-- A regra guarda os possíveis restos de αi+βj módulo d. Os campos
q, g, f certificam as identidades B = g^α, C = g^β e g^f = 1 módulo q.
Os inteiros squares e row codificam as tabelas do teste de quadrados. -/
structure MixedRule where
  q : ℕ
  g : ℕ
  f : ℕ
  alpha : ℕ
  beta : ℕ
  d : ℕ
  keep : ℕ
  squares : ℕ
  row : ℕ

def primeIndexAllowed (q row r : ℕ) : Bool :=
  row.testBit r && !(q == 11 && [0, 1, 2, 4, 7].contains r)

def MixedRule.acceptsPair (R : MixedRule) (i j : ℕ) : Bool :=
  R.keep.testBit ((R.alpha * i + R.beta * j) % R.d)

def MixedRule.valid (R : MixedRule) (B C : ℕ) : Bool :=
  let g : ZMod R.q := R.g
  decide (0 < R.q) && decide (0 < R.f) && decide (R.d ∣ R.f) &&
    decide (g ^ R.alpha = (B : ZMod R.q)) && decide (g ^ R.beta = (C : ZMod R.q)) &&
    decide (g ^ R.f = 1) && checkedSquareRow R.q R.squares R.row &&
    (List.range R.f).all (fun k => R.keep.testBit (k % R.d) ||
      !primeIndexAllowed R.q R.row ((3 * (g ^ k).val + 1) % R.q))


theorem coordinate_lift (x M t : ℕ) (hM : 0 < M) (ht : 0 < t) :
    ∃ k < t, x % M + M * k = x % (M * t) := by
  let y := x % (M * t)
  have hy : y < M * t := Nat.mod_lt _ (Nat.mul_pos hM ht)
  have hrem : y % M = x % M := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  refine ⟨y / M, (Nat.div_lt_iff_lt_mul hM).mpr (by simpa only [Nat.mul_comm t M] using hy), ?_⟩
  rw [← hrem]
  exact Nat.mod_add_div y M


/-- Para u par positivo, n−2 é 3 módulo 4. A congruência D(n) ≡ −D(2)
nesse módulo impede que D(n) seja um quadrado. -/
theorem square_parameter_not_even (u a : ℕ) (hu : 1 < u)
    (hs : numDerangements (3 * u ^ 2 + 1) = a ^ 2) : ¬ 2 ∣ u := by
  rintro ⟨v, hu2⟩
  have h4 : 4 ∣ 3 * u ^ 2 := ⟨3 * v ^ 2, by rw [hu2]; ring⟩
  have hup : 0 < 3 * u ^ 2 := by positivity
  let m := 3 * u ^ 2 - 1
  have hr : m % 4 = 3 := by dsimp [m]; omega
  have hm : Odd m := Nat.odd_iff.mpr (by omega)
  have he := transfer m m (dvd_refl m) 2
  rw [show m + 2 = 3 * u ^ 2 + 1 by dsimp [m]; omega, hs, Nat.cast_pow,
    hm.neg_one_pow, neg_one_mul, show numDerangements 2 = 1 by decide, Nat.cast_one] at he
  have hJ := (jacobiSym.at_neg_one hm).trans (ZMod.χ₄_nat_three_mod_four hr)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  exact ⟨(a : ZMod m), by simpa only [Int.cast_neg, Int.cast_one, ← sq] using he.symm⟩

theorem square_parameter_not_three_eleven (u a : ℕ) (hu : 1 < u)
    (hs : numDerangements (3 * u ^ 2 + 1) = a ^ 2) : ¬ 3 ∣ u ∧ ¬ 11 ∣ u := by
  have hp : 0 < 3 * u ^ 2 := by positivity
  have hfac (p : ℕ) :
      (3 * u ^ 2).factorization p = (3 : ℕ).factorization p + 2 * u.factorization p := by
    simp [Nat.factorization_mul (by decide : 3 ≠ 0) (pow_ne_zero 2 (by omega : u ≠ 0)),
      Nat.factorization_pow]
  constructor
  · rintro ⟨v, huv⟩
    have hd : 27 ∣ 3 * u ^ 2 := ⟨v ^ 2, by rw [huv]; ring⟩
    have hv := valuation_three (3 * u ^ 2 + 1) (by omega) (by simpa using hd)
    rw [Nat.add_sub_cancel, hfac, (show Nat.Prime 3 by decide).factorization_self] at hv
    have he := exponent_dvd_valuation _ a 2 3 hs
    omega
  · rintro ⟨v, huv⟩
    have hd : 121 ∣ 3 * u ^ 2 := ⟨3 * v ^ 2, by rw [huv]; ring⟩
    have hv := valuation_eleven (3 * u ^ 2 + 1) (by omega) (by simpa using hd)
    rw [Nat.add_sub_cancel, hfac, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 3)] at hv
    have he := exponent_dvd_valuation _ a 2 11 hs
    omega

end A000166
