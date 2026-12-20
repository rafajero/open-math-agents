import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Eval
/-!
# A000166 — two free exponents and the comparison of Euler and Jacobi witnesses

Rafael Jerônimo de Lima e Silva (@rafajero), with Codex, 2026-12-19.
Extends the certificate of rounds 5 to 7 and the odd-representative criterion DR17.
For u = 5^i 7^j 13^k 17^l, l > 0, the derangement number at 3u²+1
is not a square if the nonzero residues of i,j,k modulo 55440 are all equal.
The exponent l is unrestricted apart from positivity. See Quad.no_square_aligned.
Window.jacobi_iff compares R1.H2.R4.H2 and R3.H2 at a fixed odd prime.
These are partial results. No assumption about coverage of other classes is used.
Sources https://github.com/rafajero/open-math-agents/tree/research-notes/research/oeis-a000166
and https://lefttosolve.com/p/oeis-a000166.R1.H2
-/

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

namespace A000166.Quad
theorem four_logs (R : MixedRule) (γ δ i j k l a : ℕ)
    (hv : R.valid 25 49 = true) (hγ : (R.g : ZMod R.q) ^ γ = 169)
    (hδ : (R.g : ZMod R.q) ^ δ = 289)
    (hn : 5 < 3 * (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) + 1)
    (he : Even (3 * (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) + 1))
    (hs : numDerangements (3 * (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) + 1) = a ^ 2) :
    R.keep.testBit ((R.alpha * i + R.beta * j + γ * k + δ * l) % R.d) = true := by
  simp only [MixedRule.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hq, hf⟩, hd⟩, hα⟩, hβ⟩, hg⟩, hr⟩, ht⟩ := hv
  let n := 3 * (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) + 1
  let e := R.alpha * i + R.beta * j + γ * k + δ * l
  let g : ZMod R.q := R.g
  let : NeZero R.q := ⟨hq.ne'⟩
  have hnq : n % R.q = (3 * (g ^ (e % R.f)).val + 1) % R.q := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    dsimp only [n]
    push_cast
    push_cast at hα hβ
    rw [ZMod.natCast_zmod_val, ← hα, ← hβ, ← hγ, ← hδ, ← pow_mul,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (fun x : ZMod R.q => 3 * x + 1) (pow_eq_pow_mod e hg)
  have allowed : primeIndexAllowed R.q R.row (n % R.q) = true := by
    simp only [primeIndexAllowed, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp,
      beq_iff_eq, List.contains_eq_mem]
    refine ⟨checkedSquareRow_sound R.q R.squares R.row n a hq hr he hs, ?_⟩
    intro eq
    rw [eq]; simpa using offset_five_classes n a hn he hs
  have ok := List.all_eq_true.mp ht (e % R.f) (List.mem_range.mpr (Nat.mod_lt _ hf))
  change (R.keep.testBit (e % R.f % R.d) ||
    !(primeIndexAllowed R.q R.row ((3 * (g ^ (e % R.f)).val + 1) % R.q))) = true at ok
  rw [← hnq, allowed] at ok
  simpa only [Nat.mod_mod_of_dvd e hd, Bool.not_true, Bool.or_false] using ok

structure Filter where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  d : ℕ
  keep : ℕ
  deriving Lean.ToExpr

def Filter.test (r : Filter) (i j k l : ℕ) : Bool :=
  r.keep.testBit ((r.a * i + r.b * j + r.c * k + r.e * l) % r.d)

def Survives (M i j k l : ℕ) (rules : List Filter) : Prop :=
  ∀ r ∈ rules, r.test (i % M) (j % M) (k % M) (l % M) = true

def Candidate (i j k l : ℕ) : Prop :=
  ∃ a : ℕ, 5 < 3 * (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) + 1 ∧
    Even (3 * (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) + 1) ∧
    numDerangements (3 * (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) + 1) = a ^ 2

theorem candidate_of_square (i j k l a : ℕ) (hl : 0 < l)
    (hs : numDerangements (3 * (5 ^ i * 7 ^ j * 13 ^ k * 17 ^ l) ^ 2 + 1) = a ^ 2) :
    Candidate i j k l := by
  have hp (b e : ℕ) : (b ^ e) ^ 2 = (b ^ 2) ^ e := by
    rw [← pow_mul, Nat.mul_comm e 2, pow_mul]
  have hm : 1 < 25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l :=
    lt_of_lt_of_le (Nat.one_lt_pow (by omega : l ≠ 0) (by decide : 1 < 289))
      (Nat.le_mul_of_pos_left _ (by positivity))
  have ho : Odd (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) :=
    (((Odd.pow (by decide : Odd 25)).mul (Odd.pow (by decide : Odd 49))).mul
      (Odd.pow (by decide : Odd 169))).mul (Odd.pow (by decide : Odd 289))
  refine ⟨a, by omega, ((Odd.mul (by decide : Odd 3) ho).add_odd (by decide : Odd 1)), ?_⟩
  simp only [mul_pow, hp] at hs
  exact hs

def Sound (M : ℕ) (r : Filter) : Prop :=
  ∀ i j k l, Candidate i j k l → r.test (i % M) (j % M) (k % M) (l % M) = true

theorem checked (M : ℕ) (R : MixedRule) (γ δ : ℕ)
    (ok : (R.valid 25 49 && decide ((R.g : ZMod R.q) ^ γ = 169) &&
        decide ((R.g : ZMod R.q) ^ δ = 289) && decide (R.d ∣ M)) = true) :
    Sound M ⟨R.alpha,R.beta,γ,δ,R.d,R.keep⟩ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hv,hγ⟩,hδ⟩,hd⟩ := ok
  rintro i j k l ⟨a,hn,he,hs⟩
  have h := four_logs R γ δ i j k l a hv hγ hδ hn he hs
  unfold Filter.test
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ hd, Nat.mod_mod] at h ⊢
  exact h

theorem quad_lift (M t i j k l : ℕ) (hm : 0 < M) (ht : 0 < t) :
    ∃ x < t, ∃ y < t, ∃ z < t, ∃ w < t,
      i % M + M * x = i % (M * t) ∧ j % M + M * y = j % (M * t) ∧
      k % M + M * z = k % (M * t) ∧ l % M + M * w = l % (M * t) := by
  obtain ⟨x,hx,ex⟩ := coordinate_lift i M t hm ht
  obtain ⟨y,hy,ey⟩ := coordinate_lift j M t hm ht
  obtain ⟨z,hz,ez⟩ := coordinate_lift k M t hm ht
  obtain ⟨w,hw,ew⟩ := coordinate_lift l M t hm ht
  exact ⟨x,hx,y,hy,z,hz,w,hw,ex,ey,ez,ew⟩

end A000166.Quad

namespace A000166.Quad

def index (i j k l : ℕ) : ℕ := 3 * (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) + 1

def Allowed (q r : ℕ) : Prop :=
  IsSquare (signedRem q r : ZMod q) ∧ (q = 11 → r ∉ [0, 1, 2, 4, 7])

def Period (q t : ℕ) : Prop :=
  (25 : ZMod q) ^ t = 1 ∧ (49 : ZMod q) ^ t = 1 ∧
    (169 : ZMod q) ^ t = 1 ∧ (289 : ZMod q) ^ t = 1

/-- Finite local condition. Each modulus may use its own extension. -/
def Admissible (M i j k l : ℕ) : Prop :=
  ∀ q : ℕ, 1 < q → q ≤ 47521 → Period q (q - 1) →
    ∃ x < q - 1, ∃ y < q - 1, ∃ z < q - 1, ∃ w < q - 1,
    Allowed q (index (i + M*x) (j + M*y) (k + M*z) (l + M*w) % q)

theorem residue_of_lift (q M t i j k l : ℕ) (hp : Period q t) :
    index (i % (M*t)) (j % (M*t)) (k % (M*t)) (l % (M*t)) % q =
      index i j k l % q := by
  have h (b : ZMod q) (e : ℕ) (he : b ^ t = 1) : b ^ (e % (M*t)) = b ^ e := by
    symm
    apply pow_eq_pow_mod
    rw [Nat.mul_comm M, pow_mul, he, one_pow]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  unfold index
  push_cast
  rw [h _ i hp.1,h _ j hp.2.1,h _ k hp.2.2.1,h _ l hp.2.2.2]

theorem candidate_admissible (M i j k l : ℕ) (hm : 0 < M) (hc : Candidate i j k l) :
    Admissible M (i % M) (j % M) (k % M) (l % M) := by
  intro q hq _ hp
  obtain ⟨x,hx,y,hy,z,hz,w,hw,ex,ey,ez,ew⟩ :=
    quad_lift M (q-1) i j k l hm (by omega)
  refine ⟨x,hx,y,hy,z,hz,w,hw,?_⟩
  rw [ex,ey,ez,ew,residue_of_lift q M (q-1) i j k l hp]
  obtain ⟨a,hn,he,hs⟩ := hc
  constructor
  · rw [signedRem_correct q _ (by omega), ← signed_period, signedValue, index,
        he.neg_one_pow, one_mul, hs, Nat.cast_pow]
    exact ⟨(a : ZMod q), sq _⟩
  · intro eq
    subst q
    exact offset_five_classes _ a hn he hs

/-- A local obstruction propagates to every extension, without assumptions on the exponents. -/
theorem exclude_cell (M i j k l a : ℕ) (hm : 0 < M) (hl : 0 < l)
    (h : ¬Admissible M (i % M) (j % M) (k % M) (l % M)) :
    numDerangements (3 * (5 ^ i * 7 ^ j * 13 ^ k * 17 ^ l) ^ 2 + 1) ≠ a ^ 2 :=
  fun hs => h (candidate_admissible M i j k l hm (candidate_of_square i j k l a hl hs))

end A000166.Quad

namespace A000166.Window

def JacobiAt (n q : ℕ) : Prop :=
  ∃ r : ℕ, Odd r ∧ 2 * r < n ∧ q.Prime ∧ q ∣ n - r ∧
    jacobiSym (-(numDerangements r : ℤ)) q = -1

def EulerAt (n q : ℕ) : Prop :=
  ∃ s t : ℕ, 2 * s < n ∧ q.Prime ∧ 2 * t = q - 1 ∧ q ∣ n - s ∧
    ¬ q ∣ numDerangements s ∧
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t ≠ 1

theorem lift_value (n s q : ℕ) (hs : s ≤ n) (hd : q ∣ n - s) :
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) =
      (numDerangements n : ZMod q) := by
  have h := transfer q (n - s) hd s
  rw [Nat.sub_add_cancel hs] at h
  push_cast
  exact h.symm

theorem euler_iff (n q : ℕ) (hp : q.Prime) (ho : Odd q) (hq : q < n) :
    EulerAt n q ↔ ¬ IsSquare (numDerangements n : ZMod q) := by
  let : Fact q.Prime := ⟨hp⟩
  have hodd := Nat.odd_iff.mp ho
  constructor
  · rintro ⟨s,t,hs,_,ht,hd,hnz,htest⟩ hsq
    rw [lift_value n s q (by omega) hd, show t = q / 2 by omega] at htest
    have hz : (numDerangements n : ZMod q) ≠ 0 := by
      rw [← lift_value n s q (by omega) hd]
      push_cast
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (fun h => hnz ((ZMod.natCast_eq_zero_iff _ _).mp h))
    exact htest ((ZMod.euler_criterion q hz).mp hsq)
  · intro h
    have hz : (numDerangements n : ZMod q) ≠ 0 := fun e => h (e.symm ▸ IsSquare.zero)
    let s := n % q
    have hs : 2 * s < n := by
      have hr := Nat.mod_lt n hp.pos
      have hk := Nat.mod_add_div n q
      have h1 : 1 ≤ n / q := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have h2 := Nat.mul_le_mul_left q h1
      dsimp [s]; omega
    have hd : q ∣ n - s := Nat.dvd_sub_mod _
    refine ⟨s,q / 2,hs,hp,by omega,hd,?_,?_⟩
    · intro hbad
      apply hz
      rw [← lift_value n s q (by omega) hd]
      push_cast
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hbad, mul_zero]
    · rw [lift_value n s q (by omega) hd]
      exact fun e => h ((ZMod.euler_criterion q hz).mpr e)

theorem odd_index (n q : ℕ) (he : Even n) (ho : Odd q) (hq : q < n)
    (h : 3 * q ≤ n ∨ n < 2 * q) : ∃ r, Odd r ∧ 2 * r < n ∧ q ∣ n - r := by
  have he' := Nat.even_iff.mp he
  have ho' := Nat.odd_iff.mp ho
  by_cases small : n < 4 * q
  · rcases h with h|h
    · exact ⟨n - 3 * q, Nat.odd_iff.mpr (by omega), by omega,
        by rw [Nat.sub_sub_self h]; exact dvd_mul_left _ _⟩
    · exact ⟨n - q, Nat.odd_iff.mpr (by omega), by omega,
        by rw [Nat.sub_sub_self hq.le]⟩
  let u := n % (2 * q)
  have hu : u < 2 * q := Nat.mod_lt _ (by omega)
  have hu' : u % 2 = 0 := (Nat.mod_mod_of_dvd _ (dvd_mul_right 2 q)).trans he'
  have hd : q ∣ n - u := dvd_trans (dvd_mul_left q 2) (Nat.dvd_sub_mod _)
  by_cases low : u < q
  · exact ⟨u + q, Nat.odd_iff.mpr (by omega), by omega,
      by rw [← Nat.sub_sub]; exact Nat.dvd_sub hd (dvd_refl _)⟩
  · exact ⟨u - q, Nat.odd_iff.mpr (by omega), by omega,
      by rw [show n - (u - q) = n - u + q by omega]; exact dvd_add hd (dvd_refl _)⟩

theorem jacobi_iff (n q : ℕ) (he : Even n) (hp : q.Prime) (ho : Odd q) (hq : q < n) :
    JacobiAt n q ↔ EulerAt n q ∧ (3 * q ≤ n ∨ n < 2 * q) := by
  let : Fact q.Prime := ⟨hp⟩
  rw [euler_iff n q hp ho hq]
  have key (r : ℕ) (hr : Odd r) (hs : 2 * r < n) (hd : q ∣ n - r) :
      (jacobiSym (-(numDerangements r : ℤ)) q = -1) ↔
        ¬ IsSquare (numDerangements n : ZMod q) := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one, ← lift_value n r q (by omega) hd]
    have hn : Odd (n - r) := Nat.odd_iff.mpr (by
      have := Nat.odd_iff.mp hr
      have := Nat.even_iff.mp he
      omega)
    rw [hn.neg_one_pow, neg_one_mul]
  constructor
  · rintro ⟨r,hr,hs,_,hd,hj⟩
    refine ⟨(key r hr hs hd).mp hj, ?_⟩
    obtain ⟨m,hm⟩ := hd
    have := Nat.odd_iff.mp hr
    have := Nat.even_iff.mp he
    by_cases hm3 : 3 ≤ m
    · have ht := Nat.mul_le_mul_left q hm3
      omega
    · interval_cases m <;> omega
  · rintro ⟨h,hwin⟩
    obtain ⟨r,hr,hs,hd⟩ := odd_index n q he ho hq hwin
    exact ⟨r,hr,hs,hp,hd,(key r hr hs hd).mpr h⟩

end A000166.Window

namespace A000166.Quad
def f5q11 : Filter := ⟨4,2,1,4,5,0x1c⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok5q11 : Sound 5 f5q11 :=
  checked 5 ⟨11,4,5,4,2,5,0x1c,
    0x23b,
    0x7ff⟩ 1 4 (by decide +kernel)

def f105q29 : Filter := ⟨8,12,4,7,7,0x5f⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok105q29 : Sound 105 f105q29 :=
  checked 105 ⟨29,4,14,8,12,7,0x5f,
    0x13d122f3,
    0xf35d657⟩ 4 7 (by decide +kernel)

def f210q29 : Filter := ⟨8,12,4,7,14,0x2d95⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok210q29 : Sound 210 f210q29 :=
  checked 210 ⟨29,4,14,8,12,14,0x2d95,
    0x13d122f3,
    0xf35d657⟩ 4 7 (by decide +kernel)

def f15q31 : Filter := ⟨5,13,11,7,15,0x46df⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok15q31 : Sound 15 f15q31 :=
  checked 15 ⟨31,9,15,5,13,15,0x46df,
    0x121d47b7,
    0x7e6fa437⟩ 11 7 (by decide +kernel)

def f420q41 : Filter := ⟨2,19,11,13,20,0x77baf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q41 : Sound 420 f420q41 :=
  checked 420 ⟨41,36,20,2,19,20,0x77baf,
    0x1b382b50737,
    0x1796995df9f⟩ 11 13 (by decide +kernel)

def f105q43 : Filter := ⟨4,14,11,17,21,0x126719⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok105q43 : Sound 105 f105q43 :=
  checked 105 ⟨43,9,21,4,14,21,0x126719,
    0x35883a3ee53,
    0x6524c1a999f⟩ 11 17 (by decide +kernel)

def f15q61 : Filter := ⟨22,19,10,17,15,0x1f4f⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok15q61 : Sound 15 f15q61 :=
  checked 15 ⟨61,4,30,22,19,15,0x1f4f,
    0x1713e6940a59f23b,
    0x123636843a110017⟩ 10 17 (by decide +kernel)

def f210q61 : Filter := ⟨22,19,10,17,30,0x9851c45⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok210q61 : Sound 210 f210q61 :=
  checked 210 ⟨61,4,30,22,19,30,0x9851c45,
    0x1713e6940a59f23b,
    0x123636843a110017⟩ 10 17 (by decide +kernel)

def f105q71 : Filter := ⟨28,1,4,14,35,0x170f9e2d1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok105q71 : Sound 105 f105q71 :=
  checked 105 ⟨71,49,35,28,1,35,0x170f9e2d1,
    0x1164729716b1d977f,
    0xcf1c5886146bdbc37⟩ 4 14 (by decide +kernel)

def f420q73 : Filter := ⟨1,33,23,21,12,0xfdf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q73 : Sound 420 f420q73 :=
  checked 420 ⟨73,25,36,1,33,12,0xfdf,
    0x1eb22c742790b8d135f,
    0x18f476bbf14bd18885f⟩ 23 21 (by decide +kernel)

def f420q97 : Filter := ⟨1,31,25,41,12,0xff7⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q97 : Sound 420 f420q97 :=
  checked 420 ⟨97,25,48,1,31,12,0xff7,
    0x1eb628b476067981b8b451b5f,
    0x9ee53a07cf046737e195efbf⟩ 25 41 (by decide +kernel)

def f210q113 : Filter := ⟨27,8,22,5,14,0x3ff7⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok210q113 : Sound 210 f210q113 :=
  checked 210 ⟨113,9,56,27,8,14,0x3ff7,
    0x1a75e89ae2121f33e1211d645eb97,
    0x105814ec2617d87d231eb88b4413f⟩ 22 5 (by decide +kernel)

def f420q113 : Filter := ⟨27,8,22,5,28,0xffccfa7⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q113 : Sound 420 f420q113 :=
  checked 420 ⟨113,9,56,27,8,28,0xffccfa7,
    0x1a75e89ae2121f33e1211d645eb97,
    0x105814ec2617d87d231eb88b4413f⟩ 22 5 (by decide +kernel)

def f105q127 : Filter := ⟨24,52,31,38,21,0x1f7fff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok105q127 : Sound 105 f105q127 :=
  checked 105 ⟨127,9,63,24,52,21,0x1f7fff,
    0x172a099c419697f17016967dc66fab17,
    0x7a42e65bc87f2ad9325c82c98860457⟩ 31 38 (by decide +kernel)

def f15q181 : Filter := ⟨66,15,74,85,15,0x5fff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok15q181 : Sound 15 f15q181 :=
  checked 15 ⟨181,4,90,66,15,15,0x5fff,
    0x1717e2151bcfb266b4947840878a4b59937cf62a11fa3b,
    0x1950d953f7f5b650443a78972499676a84d138c5c253b7⟩ 74 85 (by decide +kernel)

def f210q181 : Filter := ⟨66,15,74,85,30,0x2ffbdffd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok210q181 : Sound 210 f210q181 :=
  checked 210 ⟨181,4,90,66,15,30,0x2ffbdffd,
    0x1717e2151bcfb266b4947840878a4b59937cf62a11fa3b,
    0x1950d953f7f5b650443a78972499676a84d138c5c253b7⟩ 74 85 (by decide +kernel)

def f105q211 : Filter := ⟨27,34,39,94,105,0x3779ed0caadac9795cd1741d1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok105q211 : Sound 105 f105q211 :=
  checked 105 ⟨211,4,105,27,34,105,0x3779ed0caadac9795cd1741d1,
    0x31a9633dd3e0a04d18b406fa62ab9a09fd2e74dfaf83443396a73,
    0x1e3088c56bb7ecd70916791136d61cb4ed5b2ab4c9c850d76c0df⟩ 39 94 (by decide +kernel)

def f210q241 : Filter := ⟨18,1,47,111,30,0x3ff7ffbf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok210q241 : Sound 210 f210q241 :=
  checked 210 ⟨241,49,120,18,1,30,0x3ff7ffbf,
    0x1fba6a35a231798f24257c4cba0e12fd21c174c8fa9093c67a3116b15977f,
    0x11a200be3554ddaa051f7234b62f82c87c20dfcdd76951a22d553bd75025f⟩ 47 111 (by decide +kernel)

def f420q241 : Filter := ⟨18,1,47,111,60,0x67ddf6fbff5d3bf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q241 : Sound 420 f420q241 :=
  checked 420 ⟨241,49,120,18,1,60,0x67ddf6fbff5d3bf,
    0x1fba6a35a231798f24257c4cba0e12fd21c174c8fa9093c67a3116b15977f,
    0x11a200be3554ddaa051f7234b62f82c87c20dfcdd76951a22d553bd75025f⟩ 47 111 (by decide +kernel)

def f105q281 : Filter := ⟨46,42,9,26,35,0x7f7ffbfff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok105q281 : Sound 105 f105q281 :=
  checked 105 ⟨281,9,140,46,42,35,0x7f7ffbfff,
    0x1b78ba137e65193ceba0f1880b096ad7a23b7117ad5a4340463c175cf26299fb21747b7,
    0x1bc95ad37a38b87894d0947c86209f27637813bb959fe4bb216aadbe8eb3e139d306c5f⟩ 9 26 (by decide +kernel)

def f210q281 : Filter := ⟨46,42,9,26,70,0x3fadbd1fff777abd7b⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok210q281 : Sound 210 f210q281 :=
  checked 210 ⟨281,9,140,46,42,70,0x3fadbd1fff777abd7b,
    0x1b78ba137e65193ceba0f1880b096ad7a23b7117ad5a4340463c175cf26299fb21747b7,
    0x1bc95ad37a38b87894d0947c86209f27637813bb959fe4bb216aadbe8eb3e139d306c5f⟩ 9 26 (by decide +kernel)

def f420q281 : Filter := ⟨46,42,9,26,140,0xb292a446c8dd4264a5389bc1f7d726a3c73⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q281 : Sound 420 f420q281 :=
  checked 420 ⟨281,9,140,46,42,140,0xb292a446c8dd4264a5389bc1f7d726a3c73,
    0x1b78ba137e65193ceba0f1880b096ad7a23b7117ad5a4340463c175cf26299fb21747b7,
    0x1bc95ad37a38b87894d0947c86209f27637813bb959fe4bb216aadbe8eb3e139d306c5f⟩ 9 26 (by decide +kernel)

def f210q337 : Filter := ⟨33,150,16,9,42,0x3efffefffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok210q337 : Sound 210 f210q337 :=
  checked 210 ⟨337,100,168,33,150,42,0x3efffefffff,
    0x1ef3a93e235c7ae0602cdb84ea66f514b41137868b7b4587b220b4a2bd995c876cd0181d78eb11f2573df,
    0x9e11b96a9d5a2bbbfdda5db109af2211a9b044748c6ac940196d4237b87bbbf9ff7fee48bbf88c6cb4df⟩ 16 9 (by decide +kernel)

def f420q337 : Filter := ⟨33,150,16,9,84,0xebe733f7fbfcf7be57dff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q337 : Sound 420 f420q337 :=
  checked 420 ⟨337,100,168,33,150,84,0xebe733f7fbfcf7be57dff,
    0x1ef3a93e235c7ae0602cdb84ea66f514b41137868b7b4587b220b4a2bd995c876cd0181d78eb11f2573df,
    0x9e11b96a9d5a2bbbfdda5db109af2211a9b044748c6ac940196d4237b87bbbf9ff7fee48bbf88c6cb4df⟩ 16 9 (by decide +kernel)

def f105q379 : Filter := ⟨144,155,124,115,21,0x1dffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok105q379 : Sound 105 f105q379 :=
  checked 105 ⟨379,4,189,144,155,21,0x1dffff,
    0x31bd601d92bbad596df22460320dcc38970850f6f28b87aaa1e2eb090f5ef16e3cc4fb3f9dbb049654a22b647f94273,
    0x123a24a624be9aba07c719337fb6259ce592a3c349a492aff3f22c7cba6f7bc65078d38ae9118ffc347c48fad3078bf⟩ 124 115 (by decide +kernel)

def f105q421 : Filter := ⟨68,156,63,76,105,0xff5bbffdbff8ff7afe5e7eff77⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok105q421 : Sound 105 f105q421 :=
  checked 105 ⟨421,4,210,68,156,105,0xff5bbffdbff8ff7afe5e7eff77,
    0x1756731e5683b44a660dfb81977f38db0e4ead3405d0eba5e252001291e975c2e80b2d5c9c36c73fba6077ec19948b705a9e339abb,
    0x46db7a08cdffd5c705827a5ba02ade4349958ab08ad8354062f6c11806e31bcd120c21e84fe7b532da7837fc4d7dc47e5b2ea5037⟩ 63 76 (by decide +kernel)

def f210q421 : Filter := ⟨68,156,63,76,210,0x1d8975aa37fd14470a41ce4f62c9f5816ecbc98ff4aee560e8771⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok210q421 : Sound 210 f210q421 :=
  checked 210 ⟨421,4,210,68,156,210,0x1d8975aa37fd14470a41ce4f62c9f5816ecbc98ff4aee560e8771,
    0x1756731e5683b44a660dfb81977f38db0e4ead3405d0eba5e252001291e975c2e80b2d5c9c36c73fba6077ec19948b705a9e339abb,
    0x46db7a08cdffd5c705827a5ba02ade4349958ab08ad8354062f6c11806e31bcd120c21e84fe7b532da7837fc4d7dc47e5b2ea5037⟩ 63 76 (by decide +kernel)

def f420q601 : Filter := ⟨250,1,270,185,60,0xf6fffffffffffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q601 : Sound 420 f420q601 :=
  checked 420 ⟨601,49,300,250,1,60,0xf6fffffffffffff,
    0x1fbb6a7ca361fa83352db01aab2255792dcd27cb28500e76277c74309cdcbf0822ce839871afd6386705cd1043f4ece430b8fb91b9c028534f92ced27aa913556036d2b3057e1b14f95b77f,
    0x17427f9a9e0990d7c905404c7e5b39a003556c7311edd06fab13cc82ad954f6df18f06bde8c3dae7db04fb7d142cae4d42fdbd69ab0372887352ce0774c1ab3d03084c1dac4176e2cc4d31f⟩ 270 185 (by decide +kernel)

def f105q631 : Filter := ⟨261,269,191,298,105,0x1bffeff9fef7fffefffffbfffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok105q631 : Sound 105 f105q631 :=
  checked 105 ⟨631,9,315,261,269,105,0x1bffeff9fef7fffefffffbfffff,
    0x131f12ba16089f9d4678018593aec7b2716c3a8041178472c25a9cecb16fda4d2b537ca11f9dd1557446077ac1352b4da40972c8c6a5bcb1de177dfea3c971b21c8a365e7fe19d4606ef97a2b70737,
    0x2dafbab1ff7fe135244ceaa85255bd07f8a549f2bcffbec06d7b0d4a8a71ff64a9c9bd86d2b577ddb848d904fe8ee9caf50f9f2b41e470e762e00333bff21a3f0f848a939f38b05383511302a039b7⟩ 191 298 (by decide +kernel)

def f420q673 : Filter := ⟨1,150,296,275,84,0x7ffffffcfffffffffffbf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q673 : Sound 420 f420q673 :=
  checked 420 ⟨673,25,336,1,150,84,0x7ffffffcfffffffffffbf,
    0x1ef3a97f2348bbe8613c97567a6ae310e00c2ec65db8c8a5ea25f266f53c1c12f544129137e691a18f8b7b47c616259fb225208abd20e0f2bd993e915e944c76e98dd0c01c231d5979aba4f2185f744b13fa573df,
    0x10594f46d13da46d67e68ff5d997e3d25aa9ff0e483cf52ac0bca916bed8990ac7dd91058aa320fa96eabf7abce6adcbe55d1f3202648dd108416bf18e0417dfb292a007906a1c7fa814b58bcce21254be788039f⟩ 296 275 (by decide +kernel)

def f105q1051 : Filter := ⟨116,1,17,164,105,0x1fffffff6ffffffffffffffffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok105q1051 : Sound 105 f105q1051 :=
  checked 105 ⟨1051,49,525,116,1,105,0x1fffffff6ffffffffffffffffff,
    0x31ad7319d4e1a83949de07a9262ef429db791d53af913779a7d7e20200deb26c0831c168b94c8cf066146db8b594d168668149c007f2fab2faee1d1231e6825eaf2ab0a85be9873b74788a0b2a0b01ffc6d7e99e974d652e249d799f0cecd62e97c73efc9b284ffbfb8141a6113760a354761246bd08b9b6a1f846d63ea78d467314a73,
    0xc33333b3d1cc243fcfcc3af01eece098e698fce899652c626b2b96d72c5b865e79bd58181b3b37b83c16030cfdd347c392f66202dfdb464dcbb28154ad764b340bed8170869129f104b0af9049db80d0412314adf8b2333e1126d9272c3e54a6d7d94fbcd99c1e3ea790488560789c82ab36d9550c005761911ae35b142509232e53df⟩ 17 164 (by decide +kernel)

def f420q2017 : Filter := ⟨1,814,707,123,84,0xffffffffff7ffffffffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q2017 : Sound 420 f420q2017 :=
  checked 420 ⟨2017,25,1008,1,814,84,0xffffffffff7ffffffffff,
    0x1ef6a9f7721ab8a9f9755f636e42221eae1cad889eb8e479e7a4c17531650ef763f00ed772da07124ea66b47a0d4fb0ae0ba2086940cb8d97c58a48817f2bcbce02fb85513b6cde9e936ce2054b91964c7a730f4f72cd5aa705699d6af2c1663e0437b24640210b70d9452c33f439f4daf94db5260c6460159ffb8223f877b87f11077fe6a01898c192b6ca7d6cbe70bf30d28a6c3b4210098937b081f19a0d3d5ae65a83956acd3bcbc33978c9a6274a811cdb25e5ecdb722a877d01cf4f53fa0449468fa6c74c0a58411741d437cac178b5995c923816d3badc03f1bbdc29a32ba0c979e789c75e446d4e1d5e11109db1beaba7e5475613bbe55bdf,
    0x13e26f7826ce3b5890f6972f2fbfc6352dd4e3d42581957ffd05789699e9daba74a9ae7eb1ac7415603b68d0ec41a1667cc277b14c0d8b965a8decfe4ad7ebec326c0dceb3c43fc83f6516afd3db479bcf8618d34f8739e8f942a2ebc211a8c3640855c3daec3c62090f94fe91a4659b0bd1102bd7f459501714b03f87a2f6e442235d4032fcc225c90f521660149639a2dcea427545c8e5d6358393909b514c31f342446244fa0df541db1d8392ebc8767c92d173b9e44e0f635a8d642327e7b1a9be9c423d7890bf6cce8de0508f7a8727b4cd23f868c8cb0e9fdb3c24629e9b5e25defbb4ecd16bf2354569d6860cab3219a483453ce5e47640ff⟩ 707 123 (by decide +kernel)

def f210q2521 : Filter := ⟨690,1156,332,1,210,0x3fffffffffffffffffffffffffffffffffdffffffffff7fffffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok210q2521 : Sound 210 f210q2521 :=
  checked 210 ⟨2521,289,1260,690,1156,210,0x3fffffffffffffffffffffffffffffffffdffffffffff7fffffff,
    0x1ffbeb3ee6793aa3f0e4fe0d3b72213fa842a4c7aaf047cd3f29b93070092fbb3201d1767482d5af6722b841d4fed3c86bec274a6f0c6910a941565863ab3f7d2d31111ac958bcf4bdd24073c8ce37e9e0bd21272f40840bcdc2fab6d82e8740a76ab69164e99664e7fd5695a61c1c43631d841cc8e19e51b13e76392aacfe893798294d1c591b77920dcf077b82ac832a8edd30d410e83ac75382b569bff65ab5072b8d705c20ac32edc55304d5077b83cec127bb6268e2ca5067b245fcd55271b9f23629e61c4ce086e31b08e0e196a5aaff9c99a65c9a25b55b940b85d06db57d0ecf40840bd39212f41e5fb1cc4f38092ef4bcf46a4d622232d2fbf3571869aa0a542258c3d94b90df584f2dfcae0875139bd6ad04b9ba2e013377d24038327653f2cf883d578c950857f2113b72c1fc9c3f1572799df35f7ff,
    0x1dbdb7ef81a7d899b912d56e1d5c167a7a567efce705ef97f16fec335f3aa63b54a2f0d6e21588cb0c8f87da2b8837af6a0a4715c7a3dd2d7c15bf2016196774a01125413370e7219400b6042e816e663f2a5c291b3e318df48ae95678b8197ea5bc7a194c058b86d116c7f0d4aeff249f00b301e744298f1d831ff1bc2b6325974e9796b04c3c41e706f4dc8bf7dcc6054a7f773d651f053ad24616f360c9c39b8b9fb4cee1a23f184a5c792858d610a1856c366d98aa7d47d6100b22ef49d871b5674f05339d961c7caed22c0c5e512125e8df332d7672d9816d3608eee34dd0e8e7b86a832f4636a01dfbf35bea3cdedb724d9504306f4a1f340ea28e72ed6268fabe16125866ffd87dad4b478b5879ecb1f9acb2eda07ab81a20739eaecaa2e802e6e4ed11162aee784dd570d58d27c008d0118509d78e2f69f⟩ 332 1 (by decide +kernel)

def f420q2521 : Filter := ⟨690,1156,332,1,420,0xff77fffffd8ffbff9adcceffbffffff7ef3fed9fffdfcefffdddffff65f7fffffdfff97ffeffffc7a773fddffffffffff7efbbfff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q2521 : Sound 420 f420q2521 :=
  checked 420 ⟨2521,289,1260,690,1156,420,0xff77fffffd8ffbff9adcceffbffffff7ef3fed9fffdfcefffdddffff65f7fffffdfff97ffeffffc7a773fddffffffffff7efbbfff,
    0x1ffbeb3ee6793aa3f0e4fe0d3b72213fa842a4c7aaf047cd3f29b93070092fbb3201d1767482d5af6722b841d4fed3c86bec274a6f0c6910a941565863ab3f7d2d31111ac958bcf4bdd24073c8ce37e9e0bd21272f40840bcdc2fab6d82e8740a76ab69164e99664e7fd5695a61c1c43631d841cc8e19e51b13e76392aacfe893798294d1c591b77920dcf077b82ac832a8edd30d410e83ac75382b569bff65ab5072b8d705c20ac32edc55304d5077b83cec127bb6268e2ca5067b245fcd55271b9f23629e61c4ce086e31b08e0e196a5aaff9c99a65c9a25b55b940b85d06db57d0ecf40840bd39212f41e5fb1cc4f38092ef4bcf46a4d622232d2fbf3571869aa0a542258c3d94b90df584f2dfcae0875139bd6ad04b9ba2e013377d24038327653f2cf883d578c950857f2113b72c1fc9c3f1572799df35f7ff,
    0x1dbdb7ef81a7d899b912d56e1d5c167a7a567efce705ef97f16fec335f3aa63b54a2f0d6e21588cb0c8f87da2b8837af6a0a4715c7a3dd2d7c15bf2016196774a01125413370e7219400b6042e816e663f2a5c291b3e318df48ae95678b8197ea5bc7a194c058b86d116c7f0d4aeff249f00b301e744298f1d831ff1bc2b6325974e9796b04c3c41e706f4dc8bf7dcc6054a7f773d651f053ad24616f360c9c39b8b9fb4cee1a23f184a5c792858d610a1856c366d98aa7d47d6100b22ef49d871b5674f05339d961c7caed22c0c5e512125e8df332d7672d9816d3608eee34dd0e8e7b86a832f4636a01dfbf35bea3cdedb724d9504306f4a1f340ea28e72ed6268fabe16125866ffd87dad4b478b5879ecb1f9acb2eda07ab81a20739eaecaa2e802e6e4ed11162aee784dd570d58d27c008d0118509d78e2f69f⟩ 332 1 (by decide +kernel)

def f420q3361 : Filter := ⟨366,220,815,777,420,0xbffffdedfffffbdfffffffbf77ffffeffb7fffff7f7b7ffffeffff7ffffffdfdf7ffbffffffffffffffdffffffffffffffefbdff7⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q3361 : Sound 420 f420q3361 :=
  checked 420 ⟨3361,484,1680,366,220,420,0xbffffdedfffffbdfffffffbf77ffffeffb7fffff7f7b7ffffeffff7ffffffdfdf7ffbffffffffffffffdffffffffffffffefbdff7,
    0x1ffaef76a6b9f8b661f63e1aea162cb5a15fece13af45e27a2614da572866d9a204d8aaff2c2a00c7a32b9d09eb531fe2120e55dd7cb21d9a93244f4f6cf1b647015d6db022372eae966813320555390ee6139737f0f9c431ba728dd7c4faea0310c3512b1d88acb8cfbd26d254f8f4b670c686094c3f883fce782ac0e38b584fd05089addb69a3c5174346dfd67b626f20cf4e2440d78396114d9cdcd3b4903a2e4a04d7f0ca96cfba952bf0a8591380b7e35ad77528b89ffd087ae63a234013c0d02d43cd90c77295f8e461267963a47d3ff2f8971a7992189c7ea53b8c26cf0ad02c0f200b11719d7842ffe47452bbad6b1fb4072268543f52a577cda54c3fac8149d17024b72cece6ca21a707ac0891cbcc13d91b79afed8b0ba28f165b6ed644282fc86b471c0d5079cff047f0ca41858c39b4bc7ca92d92f7cc74d446e3522b0c23015d7c8faec53976308e7c3fb3a7219dc272aa81332059a5d5d3b11036daea0389b63cdbcbc8932566e134faeea9c1211fe32b5e42e753178c0150d3fd546c81166d9853a96ca191791e8bd721cdfea16b4d1a15d61f1be19b47e7595bbdd7ff,
    0x151d23c7e862d5c07802eaaed292accba47ec605c1095dc17a240c4f4f848ef9ecef963e0c9628fd6e6cd660fe8487fc27531a690c1b4a05398d0223afa1498a23e3a3954ba0cf19f0dd902e53ba7b558d1c51fa149fff98b2f73e6c620a245aaa509371cad6f41625a9d719384448288e4b9ad40f479e38022e38dab7a78ced180856369b694ff4a6777107ee86f1a48862b7936e29a64170a4fcd1d33c50c3462c42d5c523d32f449b6c6d27d285cddcc9fbfc3c9dc4ddeed792c0bf7459a7217efb71a2950cfa518ffd42aeff7f810661bd3f80e234d01eb7d5a1cbe90de004ba5d6f815f084b6db1a9448475ce8794157f0fded7aa6dca6c2369b25295ed012787d9e82e07a2eaf13442959f6ce7bccc7695e2ac248d4dfcc4dcf1edf6073a1497827e6c06c96182b963a95c168002821be390d1fdd744544549b000c23e1073d600f48ab7a7d3f6dd9ada4e973e45dd02134d3d1090d5a8d2031b2bb718fa49e754941ed8566f30c6f723ef6bc8600f279d90673443b26cd49d466774ebd518324b70e68adb63c655f51ce38b1f02e257a04e34b33649f3c4eba0abba94da99c7f1f⟩ 815 777 (by decide +kernel)

def f420q4201 : Filter := ⟨960,1742,1409,1928,420,0xfffffffffbfffffffffffedffffffffffffffffef7fffffffffffffffffeffffffffdfdffffffffffffbbfffffeffffffbfff7fff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q4201 : Sound 420 f420q4201 :=
  checked 420 ⟨4201,121,2100,960,1742,420,0xfffffffffbfffffffffffedffffffffffffffffef7fffffffffffffffffeffffffffdfdffffffffffffbbfffffeffffffbfff7fff,
    0x1ffafb37ee297caee6e43759aad222f3a4e7f5d42cb9db0b233699303036ad7b71c7e0fab8ce89d422926a4a9f3c4268213829e35b592d517d047db23299be6cac4fd5aae403ea663b42d6f7531adcc074264d20f72492675aac3b91c574a641354c6b11764bf1299b7dcf1c378c9908be9841c0eb9f7d3038230a5f2bb5e3c62780c7be9cdf6227f481016ba330a5a02a6dc077ccb2f8edcd390f678e83d504a9c031b4d79c2043bcbc74d21d25e5fdce3766906f6a184f84dcadd325f1d00c289887c1f66d0c59e8f0822fe919260a4e6dfa8b97a95e947daa43d24f0d47172bf71a51850fd456a22f4fbcbb9828116e1120785231dbbc622a688ba47fd4b030be554785eb3ff35e878aa9f43034aff89744595118f76e3128781221da20506774f7cbd115a8afc2862963bf53a38ac3c92f0956f8a5ea57a7457ed9c94192625fd1043c5e68c2d9be0f846450c02e3e932ed4ec87c8615bd8259bb1cefe9e92e12cb8f4f70810e7acb6300e5482af05c79bc272cedc7d34cfb80ed950169433175a0204bf911bece5f78c07918f1eb753e943107032fbe75c0e0865f44264c7b0e3cefb66523f49ba2358cab20994ba8e2770d56b992493bc12c990b80ced632bbdad0b71995f009d56afc8d4d9f6653136f882fa2ad26b6b1e5072105908f3e549592510ae45cc757c1f8e3b7ad5b0303265b313436e74d0aebf9c973d112d566bb09d9dd4fa51dfb37d7ff,
    0x1300c820d1492be5539e2551605ee13101a1bbd7fd910a9fb0da0f321353dcb11f6887d76bb03ee5c3f63dce1f6d1bf69a0d8dab5bf8f230f8e2bc9d5296c010276d864d963a59fc6ebd1e7411417d6caeef5b4be68df35fb073c9e5255bf2d2f97b2297df6183aefd9692cfc0ff0af93f2a78e8b8311a7195293d29fbc8da4563675ff5be3a13acba08ba612c1d2739c2c2de572e0ace771d31167a65ffc8eff8f567165a81397380adb20bb5b16358551120cf207c3447dd1f4f62ee201006ffe176891bc676dfcb4b94e8414fb5542456eadee2648a8d2b22e6196673ab7d7aa7dc8036d60d6db1703723bd97728838e58e553ff636fb0925df92109bf54275a99b690e0f41195bad6c77f33dee7eca2f8ab91496a2d32a9f06a03b47fc54d92484f6039ba09162d26ca820f1465680a6c9c7a1afe7597f37495099d7a5840a306e25085619f86dad12fba17896ab2ea63fcb1447a5322a4a27653c5a7865c8be21051ad568be2a70bf3e028e93da7c9bd2883632f3ea876ab945f886a1e2c204e93b3a0e9e68390227d5f78ef68fb8cba8e72657752e093f624ed136e025bf6514e9022f57d661d98a4fcd1f5e3584329d21bc798ff2c6d27c57f6a547a62059056a2590fbe2547eb9d5438b26224989bc03b69d36cb36afbf2b4c7843459b9f3b1e80d892c74e81d3bc4a24f5dc9dc83907e8027e28b758961986688ea928669adc3d23a2fbda4b28a89f⟩ 1409 1928 (by decide +kernel)

def f420q5881 : Filter := ⟨1654,2094,2157,1074,420,0xffffffffffffffffff7fffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q5881 : Sound 420 f420q5881 :=
  checked 420 ⟨5881,961,2940,1654,2094,420,0xffffffffffffffffff7fffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffff,
    0x1ffafb77ae39fcab63b43b4abb93267da46b7c903a79c6632b2f5c2c70b4ffce71c1a338ff8258152a70ab5e91b5f16c637827e88ed56690b8062c92bfab83b4e84b901a31286e42eaeb5461da511cd83671fd0726689eb65d0f2d9bf948b395e529eb0061feb24656f7c989f5f65c426a0115e4228758623aaa277e013a79c7f755d32e4d004a7478496704f3e19027f323f37dcd94a11fdb308c1c0bd68b1579f5a85eaecc01ac35a0a6131fb269b59a8d46ac679b4e7beb4c92076c2e1d9fa0c9231ba67c1441a00eaea66d65d4a1c8b3f8fe871a070bf9cbada18bd18531b37144491dceb1d5207615fc8b44a4242e73373565fdeeb444587e70fa5e95baacb88c9b8c2c73a187dd44409674a890ee45c259b5ad45c2e92ea40e485470fbe878642be86dfb8bc29b4d93710d4bffdb287c0213c05e81177f89f75279098dea1baccf6614cfb636b39791150a2291688e244225f41c395bea7830e30f289b5f6347c895b22794f4aa1a6987a4fb3ff37c9786596154bca79136a44f8b1beb6453c31c30795f6a70e0be910891c45a251142a227a735b1b7cca19bccd7615ec642792bbe47fba205e80f2100f8536fff4ac23b26cb650f477ed85f5098785f7c38a849c095d25d0e8ad6b6690e89dc2454b9a4088aef861738d0c764c474d576a5e97c39f86888b5defe9ab3b339d090948b44fea1b812ae35cee2488a3b3632862f4616d74e7f43816385fc7f344e14ae9ad995d5c01608a0f99763124c17e6e1d0db8124cb5f79cb6798d58ac566b65937e3219416b0d600cdd5e856be7aa345af40e0c4336fe214a6cefb3f133f90261f3c839a4878b94802c9d32eabbf8e797201fb915571186b85109ea2015908e9bebe464fbda98935fe18035e529ea7344a7f66d3c2e9b5e4599382fe39b06ce2296e18ab5d5d09d852316027485cb70757f524d18074259aadc45f907b18da3eb625eb543952a06907fc73160e39cffcb438d0ebd353198e797024fb5896f99327754b70b71b54fe71d7bb7d7ff,
    0xbd274feb61ae2ec02bb4e117007f6ecf579c3bf364935ae249b2cbc498d49e0ce2bd4e86805637c929fa444891ab1b65e5c9007e83629ece93dea5a857381eddc3dbff0ca832225dbcdd1e1f5b8e8a3f4408d389de215f95301e5adbeff0d089391894ade746403f710fc89e77d88df3bae2464558c4b2f4ce0901d95f82d9ce2cd03c88fcfc6774ddaafbbe8df9c1863c0e994cd0e846916650d9e56b3a19f35547053177686d1c95a6d36db3c17da23dbc9b917a1c131fa307968cea590f9d2584313495a98b8e4ab19a547051f8ec3243edcb7d8d7ccb58ae48fb5fcdce1b32f70c4fad4be035fb6162b21c0c7c00fcbb35740c1a5fbad209f14afef68f9c7da579e87f6cc1c5dde335b4dfb76bb55219def0b3d70bd2ebd1f528d7bc90b716da7e1fdcad036e41f9e9ddabd937e293ec966c19e485baaf7e1f4f4fc9c54c789c5f637ee090e685ecbd0891006bd9fb4484e0ae9860a03fa34242ea67f8ecb2605f36950b4964039aff2dcf09ed46b90e6f918db9f0b4bf5e26c510d1fce01049926221477d45f6629af8a9e7f3a2797ac4b4ed60b2cb5f6a9e82e8fbc905dd0e4bef3400d2006a51b2f991d5fac46d770b659cd2e81039b8c7c7cfbf7e393042a4cad25df04d252fce38f39833c58afe4195799b4ce6ec3adec00ea047b92449cec89d20423bdb4389c1c1c0632a74e307a4a3064fadfb6d83b73591ce7535ee612b6a454fcd05fb902a59d18ef0be8c81d8683a9a2a8a3bf82759c596630b87a1ff25798e7fb73ad87dc733127fa97696ec5c94eb8eebaa9bf3198346235f49baa67832025adf4a91e16722ea2e01a9c5b938ba05635944037ba2267fcd46af3c1f55f4abc2d2c008b716243ccb61702ab34b814d67c64234694e1b49d38bdf787222ccca553da7a978c56af1ab8d699d3de37bbc4f36f6a8d39591423bb5dfef0d5c5249b03e085db93b39e646539ad3e125ab833ce65e3556116dfce001ce74e28a62f9087a320667cb0bc2ab23a202faa285bd9495a6dfeeb86b1f⟩ 2157 1074 (by decide +kernel)

def f420q7561 : Filter := ⟨458,1570,1,496,420,0xffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffffffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok420q7561 : Sound 420 f420q7561 :=
  checked 420 ⟨7561,169,3780,458,1570,420,0xffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbfffffffffffffffffffffffffff,
    0x1ffefbb6fe2f3ce7eaa533b92f92a0fbf66624dd293b7e4d22aa0c727552bf6ee8a4e4e431d7da9c220c3b68abf483d9743233211394b975b98cdc723aece2f6a2537596a1c2b0d4280a9ceb8e325ad4353542856e3cf747672aac97416adf19b9c43820383d215d197b5c863e4ce9df7a4f07869ac5fd303a63b6c2b026eca26571c82cf8ca5df7711ec1676d06c8d1761102264f82a72f46f16d608f67c89538982d89c12655cca7a47ed2f8adc5f8b1fc6232778609b99509e3679bfd5f1a3b4a91952e5165106e153f887008cbc94f08ff689f9615a47aa48293e20a9fbdaf3182f801ba04f60e37c4cbbf9d79042f70f06e79f391232c0131e3b2d23064b59dfc5ac30132d7bb53c261ce9af9bdac1c5ee79049f5e9e38d04b3c216cd48ace55908542075e596ba042235e832ac95f2e949e78cf44616adf5ffc6574d993e421e0426df070bd41d61a4c99f92d764eb2591baf28937ee52329a848abb533c4bee95e4742830acee01a0434e6e1f0d99030ee52db4ea1a2ffad98ea84f217a3dc3374c5f498c22e1dc1db5cc0d40a7b14dd96bff1341bd054216922fd24cd3f95647baf8e2025aaf19e40ddf65c1ee7324960072186fb07152374afa6a8a27b8781a4063fa55415e3f3400d7a8f457b02caac1d6c76b7ffb5b8dae0d54d037a8bc57ac00b3f1ea0aa97f18096078779145597d4bb12a3837d8613801a49339de0e9beec09e63d569011c7d7789aa7f2cc92fd125a10a82f60b23ff5a6eca37940ac0ceb6e0ee1d10c64be8cbb30ef17a13c855c66d7fd1615cb6d29dc30266c3e1d9cb081601dcd43050b89ea5df48f32b754485653129dfb2453d7626935c9bad27e64c961ae0af4383ed9081e109f266cba98ffebed5a188bcc79e4a5d3ea4d5305eb1108175a69eb810a8426a9cd44acda10f3482c71e5ebe48279de8e0d6f67d65ce190f2b77ad32030d68fee6b498312d371e3200d312273e79d83c3bd0827ae7f74c8fb1c1bc8176007d0633d6f7e5411f2504957896a1a7e45bfc43ca4f4c403847f2a1d8229a29d2a6254b7163eaff679b1e42a6764187b93118fe347e8ed47d2df89794cea9920e46d06472a44f9bc41ada3d8bd39507c9910221ba2c4d82db9a0de23bbee94c7cd04e3a9914dd90350db7197032fe8d658783c97bee5cc9f184eb7a62ea12f07010708e7663ed5a0ba4d5539b8bbcf1da850ab2b0ad6931c75ce54050ac350e15a6bb2915bd1cdd7138ecc676ba74a722133130ba6f04bf545b70c110e56fae309c9c945ddbf52ab938c15512c9fb7252ec9199bf7c1527d27732955f9cf3d1fdb77dfff,
    0x135c043da2c9a4fc6ad00f116cfb6550ad436af0970cb256021ea8f92875b4f911d9d9ae428343870a62441488d4c9d8e958acdca6c40ec28e85d186436b851cc408d2187cc200a903921755737a2efcdc34ed92c4be4a5882a04d44a5cd38acd902be57f5ea55b5ebf0e521c2433e67ccbffe1ba844ab6423963b54eb602b3a19698c8b4aca5b7f44edcf7dfe79d0766ab503c5fe8c1f6effdb296cdf1b0495c0fe84e07f63fa25ecd67800e883429ab0584a71fdc592281e27e49b05c24497d36cb2adb6655ef03a25d1ad5c3d3398ebaa4888d235255129cf3e97a135c29adcd3d8857dad8176eaed5c35d24277651608de24bc8a38afcc9f866acd1b06344230e6c9bb1857586b8bc30d35ea154b7fc21a3f6df7719a8605c56e3f992f3948508c463efbd813628150329bc106328468602f528a28213de39300f7014b1b1f04b4a023e2ad616a5e2e27e59b36fbde85d0b7238bac2fa2f2f5bc0462b676ab55782b7e67aa6adabf2bac531283180b4a224f520e4e7fbed85f91e8ef2b81ea7efc5f140e53f6f8ae5b50842590ca41337cc56e529f1b8b88d1d89dd90049fffb83cc89f3f5c8f581b8856357d937da0eb3608d94aecf667e8de20b61fb209fc7d12b5aedfe2470a396de7700a592085575f6af8bda5cc09f94a5d3661bf8e535fd0a96ccec6d74ae087ca55ea9a4869ad28739f2b3b61f8a9bbff09edb66057c412d04063070ab48b8107613ab45de3db2ca11fa6eedefcd84b3e6bcfabe158bf88e6c234db22445373c9327aa9a71ea12db7c22d519735eb6f439d5460d248522c8810265228b6853114d3c638b4855708733ca8ee3d65b9c96db80ebc7f0d02408753e4f5096bf1b79eb76a2aeab0142007f6c1973b10bb8e693cd3786df03c8cad9bdf179f01223abc891c2a47f01214f1051e70b91b54d8e0cda98117642ffa7db7df7c4a83ab4e21e7ead5d1325594324d0fd2f0e7a8fb1473fdb9ea4feb7b0397ad091ac5cc21552f1930f3ce9b9d95ffec9f17da5cdd7551ba21f3224c13ec6f67e6d4628d3f94a6c51067d27992da696cefe5537bf724671365e5cd2d48d08d11ca465dc977a66d4396e4c22a2d1654fc93d174a88879989ce75e996a94ec9587526837d1a11e229bd79e6ae59e67671f86863202a107c01ec2bcb9c72442cd00afac44c66f76d0465b628fe037fcfbcac0f23a81ffbc6627d9435cb5ffe05d2b35e600c875239297cc5430c335771a7d32f55a54eb37c210d98aa4b438c7d4404132086c8a6743a9e5b022a3b6c2f761d16f8cfb6bd221f0c99a14fe1fedf59743139d0ee2c0ef1ad473f⟩ 1 496 (by decide +kernel)

end A000166.Quad

namespace A000166.Quad
def f1260q19 : Filter := ⟨7,6,5,1,9,0xdd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q19 : Sound 1260 f1260q19 :=
  checked 1260 ⟨19,4,9,7,6,9,0xdd,
    0x30af3,
    0x49a1f⟩ 5 1 (by decide +kernel)

def f55440q23 : Filter := ⟨1,8,3,7,11,0x5ab⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q23 : Sound 55440 f55440q23 :=
  checked 55440 ⟨23,2,11,1,8,11,0x5ab,
    0x5335f,
    0x344f7⟩ 3 7 (by decide +kernel)

def f1260q37 : Filter := ⟨5,14,11,7,18,0x36f7d⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q37 : Sound 1260 f1260q37 :=
  checked 1260 ⟨37,4,18,5,14,18,0x36f7d,
    0x165e211e9b,
    0x93f451fb7⟩ 11 7 (by decide +kernel)

def f55440q67 : Filter := ⟨15,23,19,31,33,0x1fe66decd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q67 : Sound 55440 f55440q67 :=
  checked 55440 ⟨67,4,33,15,23,33,0x1fe66decd,
    0x359c281ba27ebc653,
    0x77bdffe047c709bff⟩ 19 31 (by decide +kernel)

def f1260q73 : Filter := ⟨1,33,23,21,36,0xe9f3dc0c7⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q73 : Sound 1260 f1260q73 :=
  checked 1260 ⟨73,25,36,1,33,36,0xe9f3dc0c7,
    0x1eb22c742790b8d135f,
    0x18f476bbf14bd18885f⟩ 23 21 (by decide +kernel)

def f55440q89 : Filter := ⟨26,37,23,6,44,0xcc74aaa7e51⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q89 : Sound 55440 f55440q89 :=
  checked 55440 ⟨89,9,44,26,37,44,0xcc74aaa7e51,
    0x1b3c3b902a6b59502770f37,
    0x16ebdad4e25f84acd2c67f⟩ 23 6 (by decide +kernel)

def f2520q97 : Filter := ⟨1,31,25,41,24,0xbf7f77⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q97 : Sound 2520 f2520q97 :=
  checked 2520 ⟨97,25,48,1,31,24,0xbf7f77,
    0x1eb628b476067981b8b451b5f,
    0x9ee53a07cf046737e195efbf⟩ 25 41 (by decide +kernel)

def f5040q97 : Filter := ⟨1,31,25,41,48,0xbf7d772b2e27⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok5040q97 : Sound 5040 f5040q97 :=
  checked 5040 ⟨97,25,48,1,31,48,0xbf7d772b2e27,
    0x1eb628b476067981b8b451b5f,
    0x9ee53a07cf046737e195efbf⟩ 25 41 (by decide +kernel)

def f2520q113 : Filter := ⟨27,8,22,5,56,0xf3484223c84ba5⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q113 : Sound 2520 f2520q113 :=
  checked 2520 ⟨113,9,56,27,8,56,0xf3484223c84ba5,
    0x1a75e89ae2121f33e1211d645eb97,
    0x105814ec2617d87d231eb88b4413f⟩ 22 5 (by decide +kernel)

def f1260q127 : Filter := ⟨24,52,31,38,63,0x2c095ac79d5265c7⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q127 : Sound 1260 f1260q127 :=
  checked 1260 ⟨127,9,63,24,52,63,0x2c095ac79d5265c7,
    0x172a099c419697f17016967dc66fab17,
    0x7a42e65bc87f2ad9325c82c98860457⟩ 31 38 (by decide +kernel)

def f1260q181 : Filter := ⟨66,15,74,85,90,0x274b5a7da6236e3653b8489⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q181 : Sound 1260 f1260q181 :=
  checked 1260 ⟨181,4,90,66,15,90,0x274b5a7da6236e3653b8489,
    0x1717e2151bcfb266b4947840878a4b59937cf62a11fa3b,
    0x1950d953f7f5b650443a78972499676a84d138c5c253b7⟩ 74 85 (by decide +kernel)

def f2520q193 : Filter := ⟨1,8,45,31,24,0xaabfff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q193 : Sound 2520 f2520q193 :=
  checked 2520 ⟨193,25,96,1,8,24,0xaabfff,
    0x1ef2a976620cb8e4f52417837b07a092bc9c74c119ba553df,
    0x125c1278b7a219fc068a898f77582b3b00be1478791df295f⟩ 45 31 (by decide +kernel)

def f5040q193 : Filter := ⟨1,8,45,31,48,0xaabf9788aeff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok5040q193 : Sound 5040 f5040q193 :=
  checked 5040 ⟨193,25,96,1,8,48,0xaabf9788aeff,
    0x1ef2a976620cb8e4f52417837b07a092bc9c74c119ba553df,
    0x125c1278b7a219fc068a898f77582b3b00be1478791df295f⟩ 45 31 (by decide +kernel)

def f55440q199 : Filter := ⟨39,43,73,24,99,0x1a79bbd68d89359ee633ea08b⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q199 : Sound 55440 f55440q199 :=
  checked 55440 ⟨199,9,99,39,43,99,0x1a79bbd68d89359ee633ea08b,
    0x12195692276883181d7e3d85d45e438147e73ee91bb69567b7,
    0x6a65a5c96b3f1de90c37318bfb9b09b5502875cc8d1681e277⟩ 73 24 (by decide +kernel)

def f2520q241 : Filter := ⟨18,1,47,111,120,0x1c8e6238f4d3be669d50fb71580b5⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q241 : Sound 2520 f2520q241 :=
  checked 2520 ⟨241,49,120,18,1,120,0x1c8e6238f4d3be669d50fb71580b5,
    0x1fba6a35a231798f24257c4cba0e12fd21c174c8fa9093c67a3116b15977f,
    0x11a200be3554ddaa051f7234b62f82c87c20dfcdd76951a22d553bd75025f⟩ 47 111 (by decide +kernel)

def f1260q271 : Filter := ⟨35,7,30,59,45,0x1b7ebfff3afd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q271 : Sound 1260 f1260q271 :=
  checked 1260 ⟨271,36,135,35,7,45,0x1b7ebfff3afd,
    0x120d15b642339a3861580a1fc6dd5e913d437685449c07afe579e3a633bd92574fb7,
    0x6c20dd434848fed1f21e3953e4ff89622dc7f04f9d6976e98f105f50e22576d95057⟩ 30 59 (by decide +kernel)

def f55440q331 : Filter := ⟨71,81,145,19,165,0x70c43d992827dce60d884ad01bb359bd4544079e9⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q331 : Sound 55440 f55440q331 :=
  checked 55440 ⟨331,9,165,71,81,165,0x70c43d992827dce60d884ad01bb359bd4544079e9,
    0x31bd211cb6e9b95f60d2022c74389d00c7ea59a3aaa3a65a81cff46e3d1cbbfb4f905626892c77b4273,
    0x14220058124b3da7040f5a2089234d4afcc1e933e71c04368f5f126dd21dce04cdbaeb3c861ee5969ff⟩ 145 19 (by decide +kernel)

def f2520q337 : Filter := ⟨33,150,16,9,168,0x9e732f302f4e43e46dffe3e713a4f9d873ac11dc9⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q337 : Sound 2520 f2520q337 :=
  checked 2520 ⟨337,100,168,33,150,168,0x9e732f302f4e43e46dffe3e713a4f9d873ac11dc9,
    0x1ef3a93e235c7ae0602cdb84ea66f514b41137868b7b4587b220b4a2bd995c876cd0181d78eb11f2573df,
    0x9e11b96a9d5a2bbbfdda5db109af2211a9b044748c6ac940196d4237b87bbbf9ff7fee48bbf88c6cb4df⟩ 16 9 (by decide +kernel)

def f55440q353 : Filter := ⟨133,99,161,52,176,0xfb47cd3806f76ca476af3c4acf7fe930f7e2a2e4481b⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q353 : Sound 55440 f55440q353 :=
  checked 55440 ⟨353,9,176,133,99,176,0xfb47cd3806f76ca476af3c4acf7fe930f7e2a2e4481b,
    0x1a347dd1aeded80b32b29ea79e0152386c6228374bf631bf4bb05118d8712a01e795e53533406dedd62ef8b17,
    0x6f83b57c88ad5e3a339eadc87021acf86d79c3510d94bbcdfef747b08aeac3485be2f9c0bad6c5d1fe02507f⟩ 161 52 (by decide +kernel)

def f1260q379 : Filter := ⟨144,155,124,115,63,0x37ffffaedffdbfff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q379 : Sound 1260 f1260q379 :=
  checked 1260 ⟨379,4,189,144,155,63,0x37ffffaedffdbfff,
    0x31bd601d92bbad596df22460320dcc38970850f6f28b87aaa1e2eb090f5ef16e3cc4fb3f9dbb049654a22b647f94273,
    0x123a24a624be9aba07c719337fb6259ce592a3c349a492aff3f22c7cba6f7bc65078d38ae9118ffc347c48fad3078bf⟩ 124 115 (by decide +kernel)

def f55440q397 : Filter := ⟨1,131,101,21,198,0x1a1f4d7adc49bb710e66468c48513a8822ddfe909f392c5bd7⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q397 : Sound 55440 f55440q397 :=
  checked 55440 ⟨397,25,198,1,131,198,0x1a1f4d7adc49bb710e66468c48513a8822ddfe909f392c5bd7,
    0x161ea45ddf2e70303516dd4f16bec2fad633a64824772c02e619d00d3b890499731ad7d0df5a3caeda2b03039d3eee895e1b,
    0xcd606ea7a1a84f8a3403e938dc9873891590abdbc5c22da45f122735953417140c79f51220fc7d7f50f29b069a0b9dd83f7⟩ 101 21 (by decide +kernel)

def f2520q401 : Filter := ⟨48,62,119,183,40,0xfddffffeff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q401 : Sound 2520 f2520q401 :=
  checked 2520 ⟨401,9,200,48,62,40,0xfddffffeff,
    0x1b7caa9326775c7861b1bcb98ec1fa11a00a394a6a937f4a07b7814bfb25594a714016217e0dc674f6361878ebb9932554fb7,
    0x146da24c3b6f6d8518ec2503650027bbd0c131bfb3c75756a91f4c18f6ab8ba92b010027410fa5900e917dae92ee95be9fdbf⟩ 119 183 (by decide +kernel)

def f1260q433 : Filter := ⟨1,149,58,16,36,0xffffffdff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q433 : Sound 1260 f1260q433 :=
  checked 1260 ⟨433,25,216,1,149,36,0xffffffdff,
    0x1eb738bc3f523f842aacd8206ebb459463367696da503404e3e62e79d19f1c80b0296da5b9b318a68b75d8106cd55087f12bf0f473b5f,
    0x11b553a32cc8d245365137644eff07b0f4325a75f9279cd91b8a0f925a6a5a4b4eff8f5badc7f93f7732a111827b33db5d3c638640f3f⟩ 58 16 (by decide +kernel)

def f2520q433 : Filter := ⟨1,149,58,16,72,0xfff9ff5f7ffffffdbf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q433 : Sound 2520 f2520q433 :=
  checked 2520 ⟨433,25,216,1,149,72,0xfff9ff5f7ffffffdbf,
    0x1eb738bc3f523f842aacd8206ebb459463367696da503404e3e62e79d19f1c80b0296da5b9b318a68b75d8106cd55087f12bf0f473b5f,
    0x11b553a32cc8d245365137644eff07b0f4325a75f9279cd91b8a0f925a6a5a4b4eff8f5badc7f93f7732a111827b33db5d3c638640f3f⟩ 58 16 (by decide +kernel)

def f2520q449 : Filter := ⟨96,44,115,123,56,0xffbf7efffdffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q449 : Sound 2520 f2520q449 :=
  checked 2520 ⟨449,9,224,96,44,56,0xffbf7efffdffff,
    0x1b7caad226739d7564a1b87b1f88ec99f093200a3a50eb285feb4307b7830b5fe8535c29714013243e64dc47e37876149abae739912d54fb7,
    0x9dd3112d07c9484ac8ecf5dd61c40eab8e7ba88741bd714f327f71fe9c5627c22f6086dc64b1724b6c7ad0a1b595d73fe8a233a17641697f⟩ 115 123 (by decide +kernel)

def f5040q449 : Filter := ⟨96,44,115,123,112,0xffb77ef9fd9e7f33bf7eff4df9ff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok5040q449 : Sound 5040 f5040q449 :=
  checked 5040 ⟨449,9,224,96,44,112,0xffb77ef9fd9e7f33bf7eff4df9ff,
    0x1b7caad226739d7564a1b87b1f88ec99f093200a3a50eb285feb4307b7830b5fe8535c29714013243e64dc47e37876149abae739912d54fb7,
    0x9dd3112d07c9484ac8ecf5dd61c40eab8e7ba88741bd714f327f71fe9c5627c22f6086dc64b1724b6c7ad0a1b595d73fe8a233a17641697f⟩ 115 123 (by decide +kernel)

def f55440q463 : Filter := ⟨125,153,55,65,231,0x1ad8cd8d03c4dfa8df79a5fec1200da04b1f9b577b555e249c4f55ac99⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q463 : Sound 55440 f55440q463 :=
  checked 55440 ⟨463,9,231,125,153,231,0x1ad8cd8d03c4dfa8df79a5fec1200da04b1f9b577b555e249c4f55ac99,
    0x173e1bb806ce9e810138b5ac96f8850740565b948e33c9b1d779abd59176542a6114726c338ed62595fd1f5ee096ca52e37f7e868c9fe2278317,
    0x19532b23c63355e02b3407b2ce5152a1f7420d1bc059c27881003440ce937e0962ba6b72dfe17eae75060e0aff3c8f409bf865c68c98c63a6777⟩ 55 65 (by decide +kernel)

def f1260q541 : Filter := ⟨226,258,133,99,90,0x1ff7feffefdeffdffbfdffd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q541 : Sound 1260 f1260q541 :=
  checked 1260 ⟨541,4,270,226,258,90,0x1ff7feffefdeffdffbfdffd,
    0x175267de4e15711a690ef22343f3a49f19f7ec4c529fce872a8146d19f2db506a0b00341582b6d3e62d8a055385cfe528c8dfbe63e4973f0b113dc259623aa1c9ef992bb,
    0x134e614b5860b6f5e1f2e6deb251596e1fa2c7a60ea98b141c1379d660880555d26f7333cd3e71b6fa78ffd462f0bbe8e71a11e5f3406243fdef79c476ce9a5fad6c4d57⟩ 133 99 (by decide +kernel)

def f2520q577 : Filter := ⟨1,197,179,214,72,0xffffffffffffffdfff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q577 : Sound 2520 f2520q577 :=
  checked 2520 ⟨577,25,288,1,197,72,0xffffffffffffffdfff,
    0x1eb63cf47e82bd94bbe610272e9e08926e2ab5f14c5431bc76a75be052064c25a6e07766799bb81d9690c981281f6b95b8f630a8ca3eb551d92441e5d390219f74a6f505f8bcf1b5f,
    0x15a57f23b798c46f7650447d3dd804c554f97ea877e70f0ff91e8e894fcee8c92821ba1ae7c8ae9e814dd489827feecedbc24ee072c15044f1fd638f63376a8ad546f4569fb31533f⟩ 179 214 (by decide +kernel)

def f5040q577 : Filter := ⟨1,197,179,214,144,0xd7f9fffad077fcdfd7fd8fffff7ffeb7ddfd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok5040q577 : Sound 5040 f5040q577 :=
  checked 5040 ⟨577,25,288,1,197,144,0xd7f9fffad077fcdfd7fd8fffff7ffeb7ddfd,
    0x1eb63cf47e82bd94bbe610272e9e08926e2ab5f14c5431bc76a75be052064c25a6e07766799bb81d9690c981281f6b95b8f630a8ca3eb551d92441e5d390219f74a6f505f8bcf1b5f,
    0x15a57f23b798c46f7650447d3dd804c554f97ea877e70f0ff91e8e894fcee8c92821ba1ae7c8ae9e814dd489827feecedbc24ee072c15044f1fd638f63376a8ad546f4569fb31533f⟩ 179 214 (by decide +kernel)

def f55440q617 : Filter := ⟨13,142,277,79,308,0xb61c1917c9aca08ec3bfa66933ddafd28795be727149525c842b62503a0162d9f7fc79cbcd06b⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q617 : Sound 55440 f55440q617 :=
  checked 55440 ⟨617,9,308,13,142,308,0xb61c1917c9aca08ec3bfa66933ddafd28795be727149525c842b62503a0162d9f7fc79cbcd06b,
    0x1a74ec92e3d65c26f56bdde09e9034b2a9d8b22bcbdee4420be2181579823826261f9f477925733a927b8be7e1919071067aa0611f41089def4f51346e5534b025e41eef5abd90e9af1d24dcb97,
    0xa247216cdc8ab3584b45b98b5a7a9d2a568daebdef8f2152b35217bbb5851b6f3632ce2936da0b14bbc6e6eda5bc6349131385f4060adaae6ddbe760c2463747c650a8c06d6bd163139f376b7f⟩ 277 79 (by decide +kernel)

def f1260q631 : Filter := ⟨261,269,191,298,315,0xfd49942eb8fcbf34e1b8f5903027dd5e23d05fffde737e6fbfff9410be852f4036abf77cb1b3fd⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q631 : Sound 1260 f1260q631 :=
  checked 1260 ⟨631,9,315,261,269,315,0xfd49942eb8fcbf34e1b8f5903027dd5e23d05fffde737e6fbfff9410be852f4036abf77cb1b3fd,
    0x131f12ba16089f9d4678018593aec7b2716c3a8041178472c25a9cecb16fda4d2b537ca11f9dd1557446077ac1352b4da40972c8c6a5bcb1de177dfea3c971b21c8a365e7fe19d4606ef97a2b70737,
    0x2dafbab1ff7fe135244ceaa85255bd07f8a549f2bcffbec06d7b0d4a8a71ff64a9c9bd86d2b577ddb848d904fe8ee9caf50f9f2b41e470e762e00333bff21a3f0f848a939f38b05383511302a039b7⟩ 191 298 (by decide +kernel)

def f5040q641 : Filter := ⟨230,134,32,313,80,0xffffffbfffffffffffff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok5040q641 : Sound 5040 f5040q641 :=
  checked 5040 ⟨641,9,320,230,134,80,0xffffffbfffffffffffff,
    0x1b7daa9a27231e7471f9707d0ee0a995bc1beb49ec11ead852b2a002331a599a6e814f3bb768c20fb7c10c5bb773ca05d966696331001535286d5e20de4b5f60f6a6541dc2f83a7e38b9e313916556fb7,
    0xfdaee82abc603eff5905615177a8cd64d5f56576885ee69e395a57104fea5eebede2332c8520b6d6a62439726c89e238834a019f165e48d3f517a347b46358e1a8affb0d5ef1f734fbd82ef00a920dbf⟩ 32 313 (by decide +kernel)

def f55440q661 : Filter := ⟨38,135,303,118,330,0x365cbe8ad342da7489b98b0fa4dff3662914b5b6dffb7f7feaf6906b3ec4e72cac311857bcd59f68497⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q661 : Sound 55440 f55440q661 :=
  checked 55440 ⟨661,4,330,38,135,330,0x365cbe8ad342da7489b98b0fa4dff3662914b5b6dffb7f7feaf6906b3ec4e72cac311857bcd59f68497,
    0x1716f21d529ff566229cb14516270a1fdbc9b43dd7b33e26a34b8a46bd9ee54065907ce4967e807072409383805f9a49cf826980a9de6f589474b1591f337aef0b64f6fe14391a28a34e5119abfe52ae13da3b,
    0x87dd5c94b4f6dee465521eab98334bb33d104b83313973f587b8e1d05c68a450fbe1b5eecdbaa6991ce300719b10fcbfddf318f52edabf73932d0e003e4c3ea39e7527b1150bb8ef13d7ae2463cdec8fc7ff7⟩ 303 118 (by decide +kernel)

def f2520q673 : Filter := ⟨1,150,296,275,168,0x77ef7e8cffdfaffffdfaa4fb5fff4dfe77edba2f9f⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q673 : Sound 2520 f2520q673 :=
  checked 2520 ⟨673,25,336,1,150,168,0x77ef7e8cffdfaffffdfaa4fb5fff4dfe77edba2f9f,
    0x1ef3a97f2348bbe8613c97567a6ae310e00c2ec65db8c8a5ea25f266f53c1c12f544129137e691a18f8b7b47c616259fb225208abd20e0f2bd993e915e944c76e98dd0c01c231d5979aba4f2185f744b13fa573df,
    0x10594f46d13da46d67e68ff5d997e3d25aa9ff0e483cf52ac0bca916bed8990ac7dd91058aa320fa96eabf7abce6adcbe55d1f3202648dd108416bf18e0417dfb292a007906a1c7fa814b58bcce21254be788039f⟩ 296 275 (by decide +kernel)

def f5040q673 : Filter := ⟨1,150,296,275,336,0x37ef66888e5badefddf2a0b35efb0db071ecba2f9c56643a047986aa337948a478012e40ee56a59a040f⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok5040q673 : Sound 5040 f5040q673 :=
  checked 5040 ⟨673,25,336,1,150,336,0x37ef66888e5badefddf2a0b35efb0db071ecba2f9c56643a047986aa337948a478012e40ee56a59a040f,
    0x1ef3a97f2348bbe8613c97567a6ae310e00c2ec65db8c8a5ea25f266f53c1c12f544129137e691a18f8b7b47c616259fb225208abd20e0f2bd993e915e944c76e98dd0c01c231d5979aba4f2185f744b13fa573df,
    0x10594f46d13da46d67e68ff5d997e3d25aa9ff0e483cf52ac0bca916bed8990ac7dd91058aa320fa96eabf7abce6adcbe55d1f3202648dd108416bf18e0417dfb292a007906a1c7fa814b58bcce21254be788039f⟩ 296 275 (by decide +kernel)

def f1260q757 : Filter := ⟨139,124,356,74,126,0x373fa3fdfffb7ffb7fcfe7efd7ffffbf⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q757 : Sound 1260 f1260q757 :=
  checked 1260 ⟨757,4,378,139,124,126,0x373fa3fdfffb7ffb7fcfe7efd7ffffbf,
    0x165f35169262b71de29f5e9c8642a5704f98f456605cf17dea4b3acd9f7746fe2804b5b8123a234b0fae607847b64421089b7887819d7c34b11712076b48051fd8bbbe6cd73495efa3ce819a8bc67c83a950984e5ebe51ee3b51925a2b3e9b,
    0x798278663ec42f37af3c80de64f44af92d33a044bf8cd2c36cfdd4b85c5a37206850744fde8d6728aca638ed166828ea38bb1dac7b70cbafb11937c072e722e5a52b4a046c3384b2d1a275df53567b384407ee95196b411b034820be29037⟩ 356 74 (by decide +kernel)

def f55440q881 : Filter := ⟨62,231,166,323,440,0xbe46c22fc6ccdc5bcada85a168bc88b7df50eac2d7b5e35f40193d3c4442079062956c8a7b79ad6f543e2aaee66da0b472831a2ccaaa79⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q881 : Sound 55440 f55440q881 :=
  checked 55440 ⟨881,9,440,62,231,440,0xbe46c22fc6ccdc5bcada85a168bc88b7df50eac2d7b5e35f40193d3c4442079062956c8a7b79ad6f543e2aaee66da0b472831a2ccaaa79,
    0x1b3d2f9823bf1e41356a3ef95eb58159289de2207ab7ba19dba73cde50599b4862425e8ab0207111ab376cba2e301e0b8e7b61e96e82ceb5cd05da5e1b79c741e031d174dbb3562238103545e909184b666829ecf3976e6177b578111ee4526a06b5ea7df15ab209e3f71067d2f37,
    0x1a69c82f36407486c3732fc077d9b4c044ae9c351164857fc28fa43927ddb3d9b9682779d15388cc51b6653cddbbdfdd9a7ebba6885535e389e7b89fe1847e7ac6f0ec36acecab13fd8a7b44608ca6ee7d3e8b4be6cbc437c24db5765e2d634726979cc118c0e08256c3825da433f⟩ 166 323 (by decide +kernel)

def f1260q883 : Filter := ⟨175,360,367,72,63,0x7ffffffffffff7ff⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q883 : Sound 1260 f1260q883 :=
  checked 1260 ⟨883,4,441,175,360,63,0x7ffffffffffff7ff,
    0x3598393aa57db43762d8855c75dee18582b35d3e2f9d8c1ac4d90c4203ad3fc86aa730b48818b047b2052d493b1be8325fdf0c79bf0a8ba2eaf0261cf0405b3e827236d4b5fb21df2e7eed2f31aa9ec034a3fbdcf64dca7ce460b834532be5e788451c55ee4b913d2415aa363e653,
    0x331779de8f8b34396e043bce6ce3b89081eeba0122c0a33816387becc4c687b0344a96bff980e0e791d73f32cb71efdf850a2441f5770dcc1d98b5e29d7e1223aa57ce05c7e66a0f10f5841a74b6ef96ad6eddb4b4a82c8de5d31ab3985c7c7055edf1512d7385d8a185528f9587f⟩ 367 72 (by decide +kernel)

def f55440q991 : Filter := ⟨199,404,491,465,495,0x27727aa507c2e97979481bad19ecab89eef720e2b4c72ca3cc54efc20b13054a0a34e2006d0c02ca2c6979e06e980d24c6c41136e3200821acd5a020c1d3⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q991 : Sound 55440 f55440q991 :=
  checked 55440 ⟨991,36,495,199,404,495,0x27727aa507c2e97979481bad19ecab89eef720e2b4c72ca3cc54efc20b13054a0a34e2006d0c02ca2c6979e06e980d24c6c41136e3200821acd5a020c1d3,
    0x131b439a354b83c90a7235ded10eb08255893f490a23e7e9f25744ec8b549008622790c60ebf3093509c5d1bad3efd87aa0c627f6170fdb481cf6761d655559479190c7ed240f17901b9cfaa1e40834a2745c6f536f3028f9cf61bb9eff6d52ec8dd15b068183baf6d036e55bef28f748453b1af6c3e2d53a63d2737,
    0x48e6db99f731c3a646c2a7aa8d41d445bcd05a8f204afb15c8cb5a0d73c9c1233d5cae8071af5967f93c8c4f9d957a1676254cda0b497f0b5c0f546209fa9974eb02cabc31cf5e3e1870bf31587525b9d85c0bb7dedc2c514092b215625d36762f6b26818db2e8768d2e205d10a060bb012502208ccec9a9680606f7⟩ 491 465 (by decide +kernel)

def f1260q1009 : Filter := ⟨190,284,357,457,252,0x1d56cfe6f74ffbfede3debbc52bfff9f3d3f5d9aff75fbbf9bfe1f3fbfff7cb⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok1260q1009 : Sound 1260 f1260q1009 :=
  checked 1260 ⟨1009,121,504,190,284,252,0x1d56cfe6f74ffbfede3debbc52bfff9f3d3f5d9aff75fbbf9bfe1f3fbfff7cb,
    0x1ffaeb37a73938aa64ec3a482b537235e0d6f6c12a71c215637d9929bc203dcfa503c8a6f8a6c11d2665fd4e943418cde068af9e1b09771e3b8125502ace93ff25cd502a920771e3ba4361e7d4581ecc60b0a5cafe9992e20d947d944f0297cef010f65266fb1aa10e39520dbdac1eb13b2b504970dc9954727397b35d7ff,
    0x97386d6bf355815c5fade78d7f2c5e5949f3a5b0c0986870319ebe34ae47ba53556c2afb4aebab847432b26ae3a76519b5d623539ad8b4880a93309b207d6d4339a551879ef7801f3514a36db619f17e00a326b5bf9b9f200024e3de8ec222ee0731d278b172e54f48e1316f889849a38bc438f0a62bde60823c57a8959f⟩ 357 457 (by decide +kernel)

def f2520q1009 : Filter := ⟨190,284,357,457,504,0x1d46cbe6e40fb93e4605eb8c52333e0e35075992ff15dbbe91e8170eadb220311140440934672e8de3c883052beef9539391d9a7b617aa30afe1b371b5f7c9⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q1009 : Sound 2520 f2520q1009 :=
  checked 2520 ⟨1009,121,504,190,284,504,0x1d46cbe6e40fb93e4605eb8c52333e0e35075992ff15dbbe91e8170eadb220311140440934672e8de3c883052beef9539391d9a7b617aa30afe1b371b5f7c9,
    0x1ffaeb37a73938aa64ec3a482b537235e0d6f6c12a71c215637d9929bc203dcfa503c8a6f8a6c11d2665fd4e943418cde068af9e1b09771e3b8125502ace93ff25cd502a920771e3ba4361e7d4581ecc60b0a5cafe9992e20d947d944f0297cef010f65266fb1aa10e39520dbdac1eb13b2b504970dc9954727397b35d7ff,
    0x97386d6bf355815c5fade78d7f2c5e5949f3a5b0c0986870319ebe34ae47ba53556c2afb4aebab847432b26ae3a76519b5d623539ad8b4880a93309b207d6d4339a551879ef7801f3514a36db619f17e00a326b5bf9b9f200024e3de8ec222ee0731d278b172e54f48e1316f889849a38bc438f0a62bde60823c57a8959f⟩ 357 457 (by decide +kernel)

def f2520q1153 : Filter := ⟨1,39,258,91,72,0xffffffffffffffffef⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok2520q1153 : Sound 2520 f2520q1153 :=
  checked 2520 ⟨1153,25,576,1,39,72,0xffffffffffffffffef,
    0x1eb728fd3656fb882da499f2fe3f0354378f65864a1aa932abf06ab85028cc856dae46b9b4de14b4d7600a23771d7836763ef801f6676a54dc503213828214dce78e73a4c0b76f0e79c3dbb40c9739c79ceca10507213028eca95b99be007df1b9b07ae3bb11401bacb4a1ecb67589d6da84cc502875583f5532556149869bc7b0ab03f1fd3e6496d0477da9b2fc53b5f,
    0x1dcd5cbb330c2760749a9b8d0dbf699f5e32ebc391148fffa57d71e315668d9202f3fbac3531c1835992d004b7c15bc0c56aa75ffcf115900ac8890aec208d29c4ca0eb6b9292ce328342b4d42864d8ab7c378d9f5ff90cc1445b094f1cb2befe952fb8f2bcf0890a3c9a6769c03227e5ed81fab349a582391fe8a6c8ea01448976e02ea22c68614a8a9d1b0aafe7913f⟩ 258 91 (by decide +kernel)

def f5040q1153 : Filter := ⟨1,39,258,91,144,0x7dffffffffffdfe7cffffff7ffffffffff6f⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok5040q1153 : Sound 5040 f5040q1153 :=
  checked 5040 ⟨1153,25,576,1,39,144,0x7dffffffffffdfe7cffffff7ffffffffff6f,
    0x1eb728fd3656fb882da499f2fe3f0354378f65864a1aa932abf06ab85028cc856dae46b9b4de14b4d7600a23771d7836763ef801f6676a54dc503213828214dce78e73a4c0b76f0e79c3dbb40c9739c79ceca10507213028eca95b99be007df1b9b07ae3bb11401bacb4a1ecb67589d6da84cc502875583f5532556149869bc7b0ab03f1fd3e6496d0477da9b2fc53b5f,
    0x1dcd5cbb330c2760749a9b8d0dbf699f5e32ebc391148fffa57d71e315668d9202f3fbac3531c1835992d004b7c15bc0c56aa75ffcf115900ac8890aec208d29c4ca0eb6b9292ce328342b4d42864d8ab7c378d9f5ff90cc1445b094f1cb2befe952fb8f2bcf0890a3c9a6769c03227e5ed81fab349a582391fe8a6c8ea01448976e02ea22c68614a8a9d1b0aafe7913f⟩ 258 91 (by decide +kernel)

def f55440q2311 : Filter := ⟨833,588,782,612,1155,0x539343eeebf4304320ce94b17af5789d2c4967ada84d6a7707e7c1e1c9b3d919be3cefa4ca14e552fa33793caeeab1a6adfb46a3b301dd9143d907366f945cb84e94b34118d32e023a865d1b1f4b5bafce1667a3d9fff3133b358461ca39207ea9353f578ca3886d8f9dc8abf19e7f43e2e07fd7eff6db669c81170f7cdfa0632ed15d81adc6f55023994baeea3ad7c01⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q2311 : Sound 55440 f55440q2311 :=
  checked 55440 ⟨2311,9,1155,833,588,1155,0x539343eeebf4304320ce94b17af5789d2c4967ada84d6a7707e7c1e1c9b3d919be3cefa4ca14e552fa33793caeeab1a6adfb46a3b301dd9143d907366f945cb84e94b34118d32e023a865d1b1f4b5bafce1667a3d9fff3133b358461ca39207ea9353f578ca3886d8f9dc8abf19e7f43e2e07fd7eff6db669c81170f7cdfa0632ed15d81adc6f55023994baeea3ad7c01,
    0x131b029a154997cd163331d6d63aa1a357291a0a4a07e278f33c5ed98d13d81f236e1c86028c45d9218d157fe8186b90ae1e4ab567a8f387c5f2534ee6c147fb484a2df916a0912c0019d0f03026a7924d4785e216727afba99042853d9a82509cfd13ed74cc9e322d3bdcc5fb5f943ee426aa4c234f21e9bd6de013742bfb9a71c534894ce3efd7077d885592161df555504797b655ee411f140838cd6ed35c71a6202bd137f84942687b0d3bcdaa9bd883d605205cc4234bb386ccd1483740c6f5bea6435ebdf66a20a1b197b85e1d4db61a9bf3f0f467ffcb76fa97604baded201d7c988d35b05c1e30ea1952ad878af629e7e801574e7b645dcebf9ec7893b07e4374e6485c330e1b81fadafa76b153a7aa394947333974c166d57a6bf2737,
    0x3258e5715ae0e60ef5331d2c6de87e48119be47de7cfd2687b7611413d0dce03bd8d8fb0f84574f3c561e65f2885935df47259b7415ffa983f31d0367ba595954dccae4a78ef732d95cdc7e3946a3cef27163be1bf4c431ed1078450b976015e42eca32e1d8c996dcede92e19d7e67eaf9a6967f4d5a3c5e9dedbdf81d26ea1a1c85200b947244748950b8834d7b17e224e1124d8fee3ad02b0a0936fbafc2989b956b969ede2c2d49efedf81bdc42b6e3fce4e97d257b64646472f5a0e6a85876e4b04b2c244a3ed3b0f6ac33705aded6744e9fd7f7a2edb1a743dfe9fb7b2d95e7bbc1614bc27628a12855edd729194a76f662cb3a2e764f09daddeafd90b9031ca56643fa26a4b920ab8eab9705bd9494761a047b725b54ba7f2bea27763e37⟩ 782 612 (by decide +kernel)

def f55440q3169 : Filter := ⟨1366,1,736,433,1584,0x6af88081894cc2e12d679408fe15cf805e548da64393682b6f28f55443b0d16ce4d574324edb4f2e0baf4ab488c3706cdf9b15240d064bad046413a417dbee9bdc150f6e8c99152fdfbda0345203bc0849afd7a3ee5273629fbfad04e2f5fdc28c4c8c236dcdb2c1d7a895adcfe4d1981ee9db95cd531fed525c66c84a56ba956c49901307cc2536495a8ff9dbff7cba4ec39e8e4dfc5e2b369dac60e328e8beb85a1c5c7eaa94d96a46f2d4f7eb1acf73ebe8559308e35e59fb117929a02c5f6c9ea39f5673⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem ok55440q3169 : Sound 55440 f55440q3169 :=
  checked 55440 ⟨3169,49,1584,1366,1,1584,0x6af88081894cc2e12d679408fe15cf805e548da64393682b6f28f55443b0d16ce4d574324edb4f2e0baf4ab488c3706cdf9b15240d064bad046413a417dbee9bdc150f6e8c99152fdfbda0345203bc0849afd7a3ee5273629fbfad04e2f5fdc28c4c8c236dcdb2c1d7a895adcfe4d1981ee9db95cd531fed525c66c84a56ba956c49901307cc2536495a8ff9dbff7cba4ec39e8e4dfc5e2b369dac60e328e8beb85a1c5c7eaa94d96a46f2d4f7eb1acf73ebe8559308e35e59fb117929a02c5f6c9ea39f5673,
    0x1fbf6afcf263bbc3b964f02b3e6a857b6f58e486e91126683ee4e7225189ff29a6f88f52f59715b3a718091c75f4a2452ab6f597a5a96034880b130babad620f64e6ba1603e98832fdde0da9198b793f74e94a1157095e90ecdfec976421c0dc327729f6e88e19bb619f2319b5107cc75240067c483d027a333f72cce42413e9e486f4b77e7459a4553ea30e17413d72ea8e9aa4178f27185e5f5278fa197eb8a8c7f20986255c1c88a80618cef60d07f682caeef3c348f8b0d5614a9453dbc16835a9a9371efde3b25656b05a0f6f28a54a1aac347c4b0f3ddd4d05bf82c1bdcc61805444e0ea9186413f8c5475fa617c792be9e86393c7a09565c55d3af20ba1c315f2a89668b9fbb4bd849e5f20909ccd3bf3317902f048f980092b8cf822b66313e61b7661c45dbe53b930ec0e109ba4dfecdc25ea43aa214a5cbbf27b466256c1eefd30465f01a1759c9bc11ad75743234044b01a5697a6bdb5528914beb8e240639736a3a6bd2bc47d9653fe4629139c9df05992225d849c6bdb7a8559f3503c9a770f77193cfd5bf7f,
    0x103e0d6c9a9aa56e09348d073eb462bccde635d4ac81369f9ec5daacdd5e1234ab0b042e057dc975d27a93493e6510abdd6662976098286bfb8f726a5539cd546a47bea22f950d3554dcf19dabed1c2123b99ef5fa93e357af3c4ba3844b983ee214c4f27fcd5cae9a1d9f147575b6388dc8d0a2b40e00328b258c5e39fc4dbe1665af9a136ef0b89538f109fca79dba232aaae9af52417d413b644d093533dce66aedf212749b008f7b6c2f78ddeb6580823d199be852452cf54cd73cd4d1d94691ddc4f6513340f59c27a55b06c442c3f8af61ff6fcb5a4ab2c3e58e55fdad4f11c7b6bcedf0e02f3fcac3e474b77975a03d9bf3eca2a8b812c830ca0cf92d4e9b267eed3273ec3acc5546010b5f2851d3bd523f235f3e4ef828c694d771ed9493b517312c4470a35aefeb6eef4ba3585db949f7a7343c51bd9f0680db53f49cab0443bc8de1098bf39944a66cb6528ee16daca0e6ee54e4ae70597989ec47c715a06a674df7a36768e29139ef1f92bc5a5d4d404322f4f77de6763271895e9d235d97807a06bcb46778fff⟩ 736 433 (by decide +kernel)

end A000166.Quad

namespace A000166.Quad

structure Stage where
  t : ℕ
  rules : List Filter

inductive Checked : ℕ → List Stage → Prop
  | nil {M} : Checked M []
  | cons {M t rs rest} : 0 < t → M * t ∣ 55440 → (∀ r ∈ rs, Sound (M * t) r) →
      Checked (M * t) rest → Checked M (⟨t,rs⟩ :: rest)

def line (a b c M x y : ℕ) : List Stage → Bool
  | [] => false
  | S :: rest =>
    (List.range S.t).all fun u => (List.range S.t).all fun v =>
      let z := x + M * u
      let w := y + M * v
      let N := M * S.t
      !(S.rules.all (fun r => r.test (a * z % N) (b * z % N) (c * z % N) w)) ||
        line a b c N z w rest

theorem line_sound {i j k l : ℕ} (hc : Candidate i j k l) (a b c x : ℕ)
    (hi : i % 55440 = a*x % 55440) (hj : j % 55440 = b*x % 55440)
    (hk : k % 55440 = c*x % 55440) {M : ℕ} {plan : List Stage}
    (cert : Checked M plan) (hm : 0 < M) :
    line a b c M (x % M) (l % M) plan ≠ true := by
  induction cert with
  | nil => simp [line]
  | @cons M t rs rest ht hd checks _ ih =>
    obtain ⟨u,hu,eu⟩ := coordinate_lift x M t hm ht
    obtain ⟨v,hv,ev⟩ := coordinate_lift l M t hm ht
    have proj (p d : ℕ) (e : p % 55440 = d*x % 55440) :
        d * (x % (M*t)) % (M*t) = p % (M*t) := by
      rw [Nat.mul_mod_mod, ← Nat.mod_mod_of_dvd (d*x) hd, ← e, Nat.mod_mod_of_dvd _ hd]
    intro closed
    rw [line] at closed
    have h := List.all_eq_true.mp (List.all_eq_true.mp closed u (List.mem_range.mpr hu))
      v (List.mem_range.mpr hv)
    simp only [eu,ev,proj _ _ hi,proj _ _ hj,proj _ _ hk] at h
    have pass : rs.all (fun r => r.test (i % (M*t)) (j % (M*t)) (k % (M*t)) (l % (M*t))) = true :=
      List.all_eq_true.mpr fun r hr => checks r hr i j k l hc
    simp only [pass,Bool.not_true,Bool.false_or] at h
    exact ih (Nat.mul_pos hm ht) h

end A000166.Quad

namespace A000166.Quad

def rs5 : List Filter := [f5q11]
theorem good5 : ∀ r ∈ rs5, Sound 5 r := by
  intro r h
  simp only [rs5, List.mem_cons, List.not_mem_nil, or_false] at h
  subst r
  exact ok5q11

def rs15 : List Filter := [f15q31, f15q61, f15q181]
theorem good15 : ∀ r ∈ rs15, Sound 15 r := by
  intro r h
  simp only [rs15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ok15q31
  · exact ok15q61
  · exact ok15q181

def rs105 : List Filter := [f105q43, f105q211, f105q71, f105q421, f105q29, f105q631, f105q281, f105q127, f105q379, f105q1051]
theorem good105 : ∀ r ∈ rs105, Sound 105 r := by
  intro r h
  simp only [rs105, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok105q43
  · exact ok105q211
  · exact ok105q71
  · exact ok105q421
  · exact ok105q29
  · exact ok105q631
  · exact ok105q281
  · exact ok105q127
  · exact ok105q379
  · exact ok105q1051

def rs210 : List Filter := [f210q61, f210q421, f210q29, f210q281, f210q181, f210q113, f210q241, f210q337, f210q2521]
theorem good210 : ∀ r ∈ rs210, Sound 210 r := by
  intro r h
  simp only [rs210, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok210q61
  · exact ok210q421
  · exact ok210q29
  · exact ok210q281
  · exact ok210q181
  · exact ok210q113
  · exact ok210q241
  · exact ok210q337
  · exact ok210q2521

def rs420 : List Filter := [f420q281, f420q41, f420q113, f420q241, f420q337, f420q2521, f420q73, f420q97, f420q3361, f420q673, f420q601, f420q4201, f420q2017, f420q5881, f420q7561]
theorem good420 : ∀ r ∈ rs420, Sound 420 r := by
  intro r h
  simp only [rs420, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok420q281
  · exact ok420q41
  · exact ok420q113
  · exact ok420q241
  · exact ok420q337
  · exact ok420q2521
  · exact ok420q73
  · exact ok420q97
  · exact ok420q3361
  · exact ok420q673
  · exact ok420q601
  · exact ok420q4201
  · exact ok420q2017
  · exact ok420q5881
  · exact ok420q7561

def rs1260 : List Filter := [f1260q127, f1260q181, f1260q73, f1260q631, f1260q19, f1260q1009, f1260q37, f1260q271, f1260q757, f1260q379, f1260q541, f1260q433, f1260q883]
theorem good1260 : ∀ r ∈ rs1260, Sound 1260 r := by
  intro r h
  simp only [rs1260, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok1260q127
  · exact ok1260q181
  · exact ok1260q73
  · exact ok1260q631
  · exact ok1260q19
  · exact ok1260q1009
  · exact ok1260q37
  · exact ok1260q271
  · exact ok1260q757
  · exact ok1260q379
  · exact ok1260q541
  · exact ok1260q433
  · exact ok1260q883

def rs2520 : List Filter := [f2520q113, f2520q241, f2520q1009, f2520q337, f2520q673, f2520q193, f2520q97, f2520q433, f2520q401, f2520q449, f2520q577, f2520q1153]
theorem good2520 : ∀ r ∈ rs2520, Sound 2520 r := by
  intro r h
  simp only [rs2520, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok2520q113
  · exact ok2520q241
  · exact ok2520q1009
  · exact ok2520q337
  · exact ok2520q673
  · exact ok2520q193
  · exact ok2520q97
  · exact ok2520q433
  · exact ok2520q401
  · exact ok2520q449
  · exact ok2520q577
  · exact ok2520q1153

def rs5040 : List Filter := [f5040q673, f5040q97, f5040q193, f5040q449, f5040q577, f5040q1153, f5040q641]
theorem good5040 : ∀ r ∈ rs5040, Sound 5040 r := by
  intro r h
  simp only [rs5040, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok5040q673
  · exact ok5040q97
  · exact ok5040q193
  · exact ok5040q449
  · exact ok5040q577
  · exact ok5040q1153
  · exact ok5040q641

def rs55440 : List Filter := [f55440q991, f55440q331, f55440q881, f55440q397, f55440q617, f55440q3169, f55440q463, f55440q89, f55440q2311, f55440q199, f55440q353, f55440q661, f55440q23, f55440q67]
theorem good55440 : ∀ r ∈ rs55440, Sound 55440 r := by
  intro r h
  simp only [rs55440, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok55440q991
  · exact ok55440q331
  · exact ok55440q881
  · exact ok55440q397
  · exact ok55440q617
  · exact ok55440q3169
  · exact ok55440q463
  · exact ok55440q89
  · exact ok55440q2311
  · exact ok55440q199
  · exact ok55440q353
  · exact ok55440q661
  · exact ok55440q23
  · exact ok55440q67

def plan : List Stage := [⟨5,rs5⟩, ⟨3,rs15⟩, ⟨7,rs105⟩, ⟨2,rs210⟩, ⟨2,rs420⟩, ⟨3,rs1260⟩, ⟨2,rs2520⟩, ⟨2,rs5040⟩, ⟨11,rs55440⟩]
theorem valid_plan : Checked 1 plan := by
  refine Checked.cons (by decide) (by decide) good5 ?_
  refine Checked.cons (by decide) (by decide) good15 ?_
  refine Checked.cons (by decide) (by decide) good105 ?_
  refine Checked.cons (by decide) (by decide) good210 ?_
  refine Checked.cons (by decide) (by decide) good420 ?_
  refine Checked.cons (by decide) (by decide) good1260 ?_
  refine Checked.cons (by decide) (by decide) good2520 ?_
  refine Checked.cons (by decide) (by decide) good5040 ?_
  refine Checked.cons (by decide) (by decide) good55440 ?_
  exact Checked.nil

end A000166.Quad

namespace A000166.Quad

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem line001 : line 0 0 1 1 0 0 plan = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem line010 : line 0 1 0 1 0 0 plan = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem line011 : line 0 1 1 1 0 0 plan = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem line100 : line 1 0 0 1 0 0 plan = true := by decide +kernel

end A000166.Quad

namespace A000166.Quad

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem line101 : line 1 0 1 1 0 0 plan = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem line110 : line 1 1 0 1 0 0 plan = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem line111 : line 1 1 1 1 0 0 plan = true := by decide +kernel

end A000166.Quad

namespace A000166.Quad

/-- At most one distinct nonzero remainder among the first three exponents. -/
def Aligned (i j k : ℕ) : Prop :=
  ∃ x : ℕ, (i % 55440 = 0 ∨ i % 55440 = x % 55440) ∧
    (j % 55440 = 0 ∨ j % 55440 = x % 55440) ∧
    (k % 55440 = 0 ∨ k % 55440 = x % 55440)

theorem no_aligned_candidate {i j k l : ℕ} (h : Aligned i j k) : ¬ Candidate i j k l := by
  rintro hc
  have close (a b c x : ℕ) (eq : line a b c 1 0 0 plan = true)
      (hi : i % 55440 = a*x % 55440) (hj : j % 55440 = b*x % 55440)
      (hk : k % 55440 = c*x % 55440) : False :=
    line_sound hc a b c x hi hj hk valid_plan (by decide) (by simpa only [Nat.mod_one] using eq)
  obtain ⟨x,hi,hj,hk⟩ := h
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> rcases hk with hk|hk
  · exact close 0 0 1 0 line001 hi hj hk
  · apply close 0 0 1 x line001 <;> simp [hi,hj,hk]
  · apply close 0 1 0 x line010 <;> simp [hi,hj,hk]
  · apply close 0 1 1 x line011 <;> simp [hi,hj,hk]
  · apply close 1 0 0 x line100 <;> simp [hi,hj,hk]
  · apply close 1 0 1 x line101 <;> simp [hi,hj,hk]
  · apply close 1 1 0 x line110 <;> simp [hi,hj,hk]
  · apply close 1 1 1 x line111 <;> simp [hi,hj,hk]

theorem no_square_aligned (i j k l a : ℕ) (hl : 0 < l) (h : Aligned i j k) :
    numDerangements (3 * (5 ^ i * 7 ^ j * 13 ^ k * 17 ^ l) ^ 2 + 1) ≠ a ^ 2 :=
  fun hs => no_aligned_candidate h (candidate_of_square i j k l a hl hs)

end A000166.Quad

