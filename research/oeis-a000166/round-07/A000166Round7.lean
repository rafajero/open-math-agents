import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Prod

/-!
# A000166, round 7

Two necessary quadratic-residue tests for general parameters, and the first two
four-exponent sieve stages for the 17-smooth family. The signed recurrence,
index transfer, offset-five test and square-row validator are reused from round 6.
The parity and 3-adic exclusions are reused from the earlier cumulative A000166 proof.
All finite certificates in this file are checked by the Lean kernel.
-/

namespace A000166.RoundSeven

private theorem recurrence_mod (q j : ℕ) :
    (numDerangements (j + 1) : ZMod q) =
      ((j : ZMod q) + 1) * (numDerangements j : ZMod q) - (-1 : ZMod q) ^ j := by
  have h := congrArg (fun z : ℤ => (z : ZMod q)) (numDerangements_succ j)
  push_cast at h
  exact h

/-- Um deslocamento múltiplo de q altera o resíduo apenas pelo sinal. -/
private theorem transfer (q d : ℕ) (hq : q ∣ d) (s : ℕ) :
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

private def signedValue (q n : ℕ) : ZMod q := (-1) ^ n * (numDerangements n : ZMod q)

private theorem signed_succ (q n : ℕ) :
    signedValue q (n + 1) = 1 - ((n : ZMod q) + 1) * signedValue q n := by
  rw [signedValue, recurrence_mod, pow_succ, signedValue]
  rcases neg_one_pow_eq_or (ZMod q) n with h | h <;> rw [h] <;> ring

private theorem signed_period (q n : ℕ) : signedValue q n = signedValue q (n % q) := by
  let d := q * (n / q)
  let r := n % q
  have hn : d + r = n := Nat.div_add_mod n q
  calc
    signedValue q n = signedValue q (d + r) := congrArg _ hn.symm
    _ = signedValue q r := by
      simp only [signedValue, pow_add, transfer q d (dvd_mul_right _ _) r]
      rcases neg_one_pow_eq_or (ZMod q) d with h | h <;> rw [h] <;> ring

/-- Recorrência inteira modular de F(j) = (−1)^j D(j), que permite calcular
um resíduo sem construir fatoriais nem números de desarranjos grandes. -/
private def signedRem (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | j + 1 => (1 + q - ((j + 1) * signedRem q j) % q) % q

private theorem signedRem_correct (q j : ℕ) (hq : 0 < q) :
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
private theorem offset_five_classes (n a : ℕ) (hn : 5 < n) (he : Even n)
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
private def scanSquareRow (q squares row : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len + 1, j, x => (!squares.testBit x || row.testBit j) &&
      scanSquareRow q squares row len (j + 1) ((1 + q - ((j + 1) * x) % q) % q)

private theorem scanSquareRow_member (q squares row len j r : ℕ)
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

private def checkedSquareRow (q squares row : ℕ) : Bool :=
  (List.range q).all (fun z => squares.testBit (z ^ 2 % q)) &&
    scanSquareRow q squares row q 0 (1 % q)

private theorem checkedSquareRow_sound (q squares row n a : ℕ) (hq : 0 < q)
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

/-! ## Two quadratic-residue tests for unrestricted prime support -/

private theorem odd_sq_mod8 (u : ℕ) (hu : Odd u) : u ^ 2 % 8 = 1 := by
  have check : ∀ r : Fin 8, r.val % 2 = 1 → r.val ^ 2 % 8 = 1 := by decide
  rw [Nat.pow_mod]
  apply check ⟨u % 8, Nat.mod_lt _ (by decide)⟩
  change u % 8 % 2 = 1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
  exact Nat.odd_iff.mp hu

private theorem square_mod3 (u : ℕ) : u ^ 2 % 3 = 0 ∨ u ^ 2 % 3 = 1 := by
  have check : ∀ r : Fin 3, r.val ^ 2 % 3 = 0 ∨ r.val ^ 2 % 3 = 1 := by decide
  simpa only [← Nat.pow_mod] using check ⟨u % 3, Nat.mod_lt _ (by decide)⟩

private theorem three_gcd {m : ℕ} (h : ¬3 ∣ m) : Int.gcd 3 (m : ℤ) = 1 := by
  change Nat.Coprime 3 m
  exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2 h

private theorem square_from_symbol {p m : ℕ} [Fact p.Prime]
    (h : jacobiSym (m : ℤ) p ≠ -1) : IsSquare (m : ZMod p) := by
  by_contra hbad
  apply h
  apply (ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a := (m : ℤ)) (p := p)).2
  simpa using hbad

/-- For every odd u > 1, a square at n = 3u²+1 forces u²−2 to be a square
modulo 103. The zero residue is admitted. -/
theorem offset_seven {u a : ℕ} (hu : 1 < u) (ho : Odd u)
    (hs : numDerangements (3 * u ^ 2 + 1) = a ^ 2) :
    IsSquare ((u : ZMod 103) ^ 2 - 2) := by
  let m := u ^ 2 - 2
  have hl : 4 ≤ u ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ u) 2
  have hm : u ^ 2 = m + 2 := by dsimp [m]; omega
  have hr := odd_sq_mod8 u ho
  have hm8 : m % 8 = 7 := by omega
  have hm4 : m % 4 = 3 := by omega
  have hm2 : m % 2 = 1 := by omega
  have hodd : Odd m := Nat.odd_iff.mpr hm2
  have hcop : ¬3 ∣ m := by
    obtain h | h := square_mod3 u <;> rintro ⟨t, ht⟩ <;> omega
  have tr := transfer m (3 * m) (dvd_mul_left m 3) 7
  rw [show 3 * m + 7 = 3 * u ^ 2 + 1 by omega, hs, Nat.cast_pow,
    ((by decide : Odd 3).mul hodd).neg_one_pow, neg_one_mul] at tr
  have hn : jacobiSym (-1854) m ≠ -1 := by
    intro h
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
    refine ⟨(a : ZMod m), ?_⟩
    simpa only [show numDerangements 7 = 1854 by decide, Int.cast_neg, Int.cast_ofNat,
      Nat.cast_ofNat, ← sq] using tr.symm
  have htwo : jacobiSym (-2) m = -1 := by
    rw [jacobiSym.at_neg_two hodd, ZMod.χ₈'_nat_eq_if_mod_eight, hm2, hm8]
    decide
  have hrec := jacobiSym.quadratic_reciprocity_three_mod_four (a := 103) (b := m)
    (by decide) hm4
  have hsym : jacobiSym (-1854) m = jacobiSym m 103 := by
    rw [show (-1854 : ℤ) = 3 ^ 2 * ((-2) * 103) by decide, jacobiSym.mul_left,
      jacobiSym.sq_one' (three_gcd hcop), one_mul, jacobiSym.mul_left, htwo]
    change -1 * jacobiSym (103 : ℕ) m = _
    rw [hrec]; ring
  rw [hsym] at hn
  let _ : Fact (Nat.Prime 103) := ⟨by decide⟩
  have heq := congrArg (fun x : ℕ => (x : ZMod 103)) hm
  push_cast at heq
  simpa only [heq, add_sub_cancel_right] using square_from_symbol hn

private theorem prime16481 : Nat.Prime 16481 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  have check : ∀ d : Fin 129, 2 ≤ d.val → ¬ d.val ∣ 16481 := by decide +kernel
  intro d hd hbound
  have hsqrt : Nat.sqrt 16481 < 129 := Nat.sqrt_lt.mpr (by decide)
  exact check ⟨d, by omega⟩ hd

/-- For odd u > 1 coprime to 3, the offset n−10 yields a second independent
necessary square residue at the prime 16481. -/
theorem offset_ten {u a : ℕ} (hu : 1 < u) (ho : Odd u) (h3 : ¬3 ∣ u)
    (hs : numDerangements (3 * u ^ 2 + 1) = a ^ 2) :
    IsSquare ((u : ZMod 16481) ^ 2 - 3) := by
  let m := (u ^ 2 - 3) / 2
  have hl : 4 ≤ u ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ u) 2
  have hr := odd_sq_mod8 u ho
  have hm : u ^ 2 = 2 * m + 3 := by dsimp [m]; omega
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hcop : ¬3 ∣ m := by
    rintro ⟨t, ht⟩
    apply h3
    apply (by decide : Nat.Prime 3).dvd_of_dvd_pow (n := 2)
    omega
  have tr := transfer m (6 * m) (dvd_mul_left m 6) 10
  rw [show 6 * m + 10 = 3 * u ^ 2 + 1 by omega, hs, Nat.cast_pow,
    ((by decide : Even 6).mul_right m).neg_one_pow, one_mul] at tr
  have hn : jacobiSym 1334961 m ≠ -1 := by
    intro h
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
    refine ⟨(a : ZMod m), ?_⟩
    simpa only [show numDerangements 10 = 1334961 by decide, Int.cast_ofNat,
      Nat.cast_ofNat, ← sq] using tr.symm
  have hsym : jacobiSym 1334961 m = jacobiSym m 16481 := by
    rw [show (1334961 : ℤ) = (3 ^ 2) ^ 2 * 16481 by decide, jacobiSym.mul_left,
      jacobiSym.pow_left, jacobiSym.sq_one' (three_gcd hcop), one_pow, one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four (a := 16481) (by decide) hodd
  rw [hsym] at hn
  let _ : Fact (Nat.Prime 16481) := ⟨prime16481⟩
  have heq := congrArg (fun x : ℕ => (x : ZMod 16481)) hm
  push_cast at heq
  have htwo : IsSquare (2 : ZMod 16481) := ⟨1811, by decide⟩
  simpa only [heq, add_sub_cancel_right] using htwo.mul (square_from_symbol hn)

/-- The ordinary residue test used together with the two offset tests. -/
theorem ordinary_square_residue (q n a : ℕ) (he : Even n)
    (hs : numDerangements n = a ^ 2) :
    IsSquare ((-1 : ZMod q) ^ (n % q) * (numDerangements (n % q) : ZMod q)) := by
  change IsSquare (signedValue q (n % q))
  rw [← signed_period, signedValue, he.neg_one_pow, one_mul, hs, Nat.cast_pow]
  exact ⟨_, pow_two _⟩

private def residue (q : ℕ) : ℕ → ZMod q
  | 0 => 1
  | j + 1 => ((j : ZMod q) + 1) * residue q j - (-1 : ZMod q) ^ j

private theorem residue_correct (q j : ℕ) :
    (numDerangements j : ZMod q) = residue q j := by
  induction j with
  | zero => simp [residue]
  | succ j ih => rw [recurrence_mod, ih, residue]

private def cofactor (j : ℕ) := numDerangements j + numDerangements (j + 1)

private theorem cofactor_test (q d r : ℕ) (h : q ∣ d) :
    q ∣ cofactor (d + r) ↔ residue q r + residue q (r + 1) = 0 := by
  rw [← ZMod.natCast_eq_zero_iff, cofactor, Nat.cast_add, Nat.add_assoc,
    transfer q d h r, transfer q d h (r + 1), ← mul_add,
    (isUnit_one.neg.pow d).mul_right_eq_zero, residue_correct, residue_correct]

private theorem valuation_of_exact_dvd {p c e : ℕ} (hp : p.Prime)
    (low : p ^ e ∣ c) (high : ¬p ^ (e + 1) ∣ c) : c.factorization p = e := by
  have hc : c ≠ 0 := fun h => high (h ▸ dvd_zero _)
  have hlo := (hp.pow_dvd_iff_le_factorization hc).1 low
  have hhi := mt (hp.pow_dvd_iff_le_factorization hc).2 high
  omega

private theorem shifted_valuation (p e d r : ℕ) (hp : p.Prime) (hd : p ^ (e + 1) ∣ d)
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
private theorem valuation_three (n : ℕ) (hn : 1 < n) (h : 27 ∣ n - 1) :
    (numDerangements n).factorization 3 = (n - 1).factorization 3 + 2 := by
  obtain ⟨j,hj⟩ := h
  cases j with
  | zero => omega
  | succ m =>
    have hindex : n = 27 * m + 26 + 2 := by omega
    rw [hindex]
    exact shifted_valuation 3 2 (27 * m) 26 (by decide) (dvd_mul_right 27 m) (by decide) (by decide)

set_option maxRecDepth 4096 in
/-- Para u par positivo, n−2 é 3 módulo 4. A congruência D(n) ≡ −D(2)
nesse módulo impede que D(n) seja um quadrado. -/
private theorem square_parameter_not_even (u a : ℕ) (hu : 1 < u)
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

private theorem square_parameter_not_three (u a : ℕ) (hu : 1 < u)
    (hs : numDerangements (3 * u ^ 2 + 1) = a ^ 2) : ¬3 ∣ u := by
  have hp : 0 < 3 * u ^ 2 := by positivity
  rintro ⟨v, huv⟩
  have hd : 27 ∣ 3 * u ^ 2 := ⟨v ^ 2, by rw [huv]; ring⟩
  have hv := valuation_three (3 * u ^ 2 + 1) (by omega) (by simpa using hd)
  have hf : (3 * u ^ 2).factorization 3 = 1 + 2 * u.factorization 3 := by
    simp [Nat.factorization_mul (by decide : 3 ≠ 0) (pow_ne_zero 2 (by omega : u ≠ 0)),
      Nat.factorization_pow, (by decide : Nat.Prime 3).factorization_self]
  have he : 2 ∣ (numDerangements (3 * u ^ 2 + 1)).factorization 3 :=
    ⟨a.factorization 3, by simp [hs, Nat.factorization_pow]⟩
  rw [Nat.add_sub_cancel, hf] at hv
  omega

/-- Without a smoothness, parity, or coprimality assumption on u, every
nontrivial square in the parameter branch must pass both offset tests. -/
theorem square_forces_offsets {u a : ℕ} (hu : 1 < u)
    (hs : numDerangements (3 * u ^ 2 + 1) = a ^ 2) :
    Odd u ∧ ¬3 ∣ u ∧ IsSquare ((u : ZMod 103) ^ 2 - 2) ∧
      IsSquare ((u : ZMod 16481) ^ 2 - 3) := by
  have h2 := square_parameter_not_even u a hu hs
  have ho : Odd u := Nat.odd_iff.mpr (by omega)
  have h3 := square_parameter_not_three u a hu hs
  exact ⟨ho, h3, offset_seven hu ho hs, offset_ten hu ho h3 hs⟩

/-- Two complete arithmetic progressions illustrate the first offset test. -/
theorem no_square_one_or_minus_one_mod_103 (u a : ℕ) (hu : 1 < u)
    (hr : u % 103 = 1 ∨ u % 103 = 102) :
    numDerangements (3 * u ^ 2 + 1) ≠ a ^ 2 := by
  intro hs
  obtain ⟨_, _, hs103, _⟩ := square_forces_offsets hu hs
  have hn : ¬ IsSquare ((-1 : ℤ) : ZMod 103) :=
    ZMod.nonsquare_of_jacobiSym_eq_neg_one (by decide +kernel : jacobiSym (-1) 103 = -1)
  apply hn
  have huv : ((u : ZMod 103) ^ 2 - 2) = ((-1 : ℤ) : ZMod 103) := by
    rw [← ZMod.natCast_mod u 103]; rcases hr with h | h <;> rw [h] <;> decide
  rwa [← huv]

/-! ## Four-exponent reduction through period 15 -/

private def index4 (i j k l : ℕ) : ℕ :=
  3 * (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) + 1

private structure Rule where
  q : ℕ
  generator : ℕ
  order : ℕ
  alpha : ℕ
  beta : ℕ
  gamma : ℕ
  delta : ℕ
  period : ℕ
  kept : List ℕ
  squares : ℕ
  row : ℕ

private def allowed (q row r : ℕ) : Bool :=
  row.testBit r && !(q == 11 && [0, 1, 2, 4, 7].contains r)

private def Rule.valid (R : Rule) : Bool :=
  let g : ZMod R.q := R.generator
  decide (0 < R.q ∧ 0 < R.order ∧ R.period ∣ R.order ∧ g ^ R.alpha = 25 ∧
    g ^ R.beta = 49 ∧ g ^ R.gamma = 169 ∧ g ^ R.delta = 289 ∧ g ^ R.order = 1) &&
    checkedSquareRow R.q R.squares R.row &&
    (List.range R.order).all (fun h => decide (h % R.period ∈ R.kept) ||
      !allowed R.q R.row ((3 * (g ^ h).val + 1) % R.q))

private theorem Rule.sound (R : Rule) (i j k l a : ℕ) (hv : R.valid = true)
    (hn : 5 < index4 i j k l) (he : Even (index4 i j k l))
    (hs : numDerangements (index4 i j k l) = a ^ 2) :
    (R.alpha * i + R.beta * j + R.gamma * k + R.delta * l) % R.period ∈ R.kept := by
  simp only [Rule.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hq, hf, hd, hα, hβ, hγ, hδ, hg⟩, hr⟩, ht⟩ := hv
  let n := index4 i j k l
  let e := R.alpha * i + R.beta * j + R.gamma * k + R.delta * l
  let g : ZMod R.q := R.generator
  let _ : NeZero R.q := ⟨hq.ne'⟩
  have hnq : n % R.q = (3 * (g ^ (e % R.order)).val + 1) % R.q := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    dsimp only [n, index4]
    push_cast
    rw [ZMod.natCast_zmod_val, ← hα, ← hβ, ← hγ, ← hδ, ← pow_mul,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (fun x : ZMod R.q => 3 * x + 1) (pow_eq_pow_mod e hg)
  have hok : allowed R.q R.row (n % R.q) = true := by
    simp only [allowed, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp,
      beq_iff_eq, List.contains_eq_mem]
    refine ⟨checkedSquareRow_sound R.q R.squares R.row n a hq hr he hs, ?_⟩
    intro h11
    rw [h11]; simpa using offset_five_classes n a hn he hs
  have h := List.all_eq_true.mp ht (e % R.order) (List.mem_range.mpr (Nat.mod_lt _ hf))
  change (decide (e % R.order % R.period ∈ R.kept) ||
    !(allowed R.q R.row ((3 * (g ^ (e % R.order)).val + 1) % R.q))) = true at h
  rw [← hnq, hok] at h
  simpa only [Nat.mod_mod_of_dvd e hd, Bool.not_true, Bool.or_false, decide_eq_true_eq] using h

private def rule11 : Rule := ⟨11, 4, 5, 4, 2, 1, 4, 5, [2, 3, 4], 0x23b, 0x7ff⟩
private def rule31 : Rule := ⟨31, 9, 15, 5, 13, 11, 7, 15,
  [0, 1, 2, 3, 4, 6, 7, 9, 10, 14], 0x121d47b7, 0x7e6fa437⟩
private def rule61 : Rule := ⟨61, 4, 30, 22, 19, 10, 17, 15,
  [0, 1, 2, 3, 6, 8, 9, 10, 11, 12], 0x1713e6940a59f23b, 0x123636843a110017⟩
private def rule181 : Rule := ⟨181, 4, 90, 66, 15, 74, 85, 15,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14],
  0x1717e2151bcfb266b4947840878a4b59937cf62a11fa3b,
  0x1950d953f7f5b650443a78972499676a84d138c5c253b7⟩

def passes5 (i j k l : ℕ) : Bool :=
  [2, 3, 4].contains ((4*i + 2*j + k + 4*l) % 5)

def passes15 (i j k l : ℕ) : Bool :=
  passes5 i j k l &&
  [0, 1, 2, 3, 4, 6, 7, 9, 10, 14].contains ((5*i + 13*j + 11*k + 7*l) % 15) &&
  [0, 1, 2, 3, 6, 8, 9, 10, 11, 12].contains ((22*i + 19*j + 10*k + 17*l) % 15) &&
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14].contains ((66*i + 15*j + 74*k + 85*l) % 15)

set_option maxRecDepth 8192 in
/-- Every hypothetical nontrivial square in the four-prime family survives
both prefix stages, for arbitrary natural exponents. -/
theorem square_forces_prefix (i j k l a : ℕ) (hu : 1 < 5^i * 7^j * 13^k * 17^l)
    (hs : numDerangements (3 * (5^i * 7^j * 13^k * 17^l)^2 + 1) = a^2) :
    passes15 i j k l = true := by
  have powSwap (b e : ℕ) : (b ^ e)^2 = (b^2)^e := by
    rw [← pow_mul, Nat.mul_comm e 2, pow_mul]
  have hx : 3 * (5^i * 7^j * 13^k * 17^l)^2 + 1 = index4 i j k l := by
    simp only [index4, mul_pow, powSwap]
    rfl
  have hn : 5 < index4 i j k l := by
    rw [← hx]
    have := Nat.pow_le_pow_left (by omega : 2 ≤ 5^i * 7^j * 13^k * 17^l) 2
    omega
  have he : Even (index4 i j k l) := by
    unfold index4
    exact ((by decide : Odd 3).mul
      (((((by decide : Odd 25).pow).mul ((by decide : Odd 49).pow)).mul
        ((by decide : Odd 169).pow)).mul ((by decide : Odd 289).pow))).add_odd (by decide : Odd 1)
  rw [hx] at hs
  have h11 := rule11.sound i j k l a (by decide +kernel) hn he hs
  have h31 := rule31.sound i j k l a (by decide +kernel) hn he hs
  have h61 := rule61.sound i j k l a (by decide +kernel) hn he hs
  have h181 := rule181.sound i j k l a (by decide +kernel) hn he hs
  simp only [passes15, passes5, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]
  exact ⟨⟨⟨by simpa only [rule11, one_mul] using h11, h31⟩, h61⟩, h181⟩

private def sumBelow (m : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range m).map f).sum

def countClasses (m : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ :=
  sumBelow m fun i => sumBelow m fun j => sumBelow m fun k =>
    sumBelow m fun l => if test i j k l then 1 else 0

theorem count_period5 : countClasses 5 passes5 = 375 := by decide +kernel

/-! The four logarithmic coordinates are independent modulo 15. Checking a
4 by 4 inverse suffices to count the second stage without a 15⁴-case proof. -/

abbrev Coordinates := Fin 4 → ZMod 15

private def forward : Matrix (Fin 4) (Fin 4) (ZMod 15) :=
  !![4, 2, 1, 4; 5, 13, 11, 7; 22, 19, 10, 17; 66, 15, 74, 85]

private def backward : Matrix (Fin 4) (Fin 4) (ZMod 15) :=
  !![3, 7, 2, 10; 12, 2, 14, 9; 8, 2, 12, 14; 8, 14, 3, 12]

def phaseEquiv : Coordinates ≃ Coordinates where
  toFun := forward.mulVec
  invFun := backward.mulVec
  left_inv x := by
    rw [Matrix.mulVec_mulVec, show backward * forward = 1 by decide +kernel, Matrix.one_mulVec]
  right_inv x := by
    rw [Matrix.mulVec_mulVec, show forward * backward = 1 by decide +kernel, Matrix.one_mulVec]

private def first (x : ZMod 15) := [2, 3, 4].contains (x.val % 5)
private def second (x : ZMod 15) := [0, 1, 2, 3, 4, 6, 7, 9, 10, 14].contains x.val
private def third (x : ZMod 15) := [0, 1, 2, 3, 6, 8, 9, 10, 11, 12].contains x.val
private def fourth (x : ZMod 15) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14].contains x.val

def phaseOK (v : Coordinates) : Prop :=
  first (v 0) = true ∧ second (v 1) = true ∧ third (v 2) = true ∧ fourth (v 3) = true
instance (v : Coordinates) : Decidable (phaseOK v) := by unfold phaseOK; infer_instance

/-- The coordinate description and the direct integer predicates classify the
same tuples. -/
theorem passes15_iff_phases (i j k l : ℕ) :
    passes15 i j k l = true ↔ phaseOK (phaseEquiv ![(i : ZMod 15), j, k, l]) := by
  have hx : phaseEquiv ![(i : ZMod 15), j, k, l] =
      ![((4*i + 2*j + k + 4*l : ℕ) : ZMod 15),
        ((5*i + 13*j + 11*k + 7*l : ℕ) : ZMod 15),
        ((22*i + 19*j + 10*k + 17*l : ℕ) : ZMod 15),
        ((66*i + 15*j + 74*k + 85*l : ℕ) : ZMod 15)] := by
    funext r
    fin_cases r <;> simp [phaseEquiv, forward, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hx]
  change _ ↔ first (((4*i + 2*j + k + 4*l : ℕ) : ZMod 15)) = true ∧
    second (((5*i + 13*j + 11*k + 7*l : ℕ) : ZMod 15)) = true ∧
    third (((22*i + 19*j + 10*k + 17*l : ℕ) : ZMod 15)) = true ∧
    fourth (((66*i + 15*j + 74*k + 85*l : ℕ) : ZMod 15)) = true
  simp only [first, second, third, fourth, passes15, passes5, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 15), Bool.and_eq_true, and_assoc]

private def splitPhases : {v : Coordinates // phaseOK v} ≃
    ({x : ZMod 15 // first x = true} × {x : ZMod 15 // second x = true} ×
     {x : ZMod 15 // third x = true} × {x : ZMod 15 // fourth x = true}) where
  toFun v := (⟨v.1 0, v.2.1⟩, ⟨v.1 1, v.2.2.1⟩, ⟨v.1 2, v.2.2.2.1⟩, ⟨v.1 3, v.2.2.2.2⟩)
  invFun v := ⟨![v.1.1, v.2.1.1, v.2.2.1.1, v.2.2.2.1],
    ⟨v.1.2, v.2.1.2, v.2.2.1.2, v.2.2.2.2⟩⟩
  left_inv v := by apply Subtype.ext; funext r; fin_cases r <;> rfl
  right_inv v := by rfl

/-- Exactly 12,600 exponent classes out of 15⁴ satisfy the necessary constraints. -/
theorem count_period15 : Fintype.card {v : Coordinates // phaseOK (phaseEquiv v)} = 12600 := by
  let e : {v : Coordinates // phaseOK (phaseEquiv v)} ≃ {v : Coordinates // phaseOK v} :=
    phaseEquiv.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr (e.trans splitPhases)]
  simp only [Fintype.card_prod]
  have h₁ : Fintype.card {x : ZMod 15 // first x = true} = 9 := by decide +kernel
  have h₂ : Fintype.card {x : ZMod 15 // second x = true} = 10 := by decide +kernel
  have h₃ : Fintype.card {x : ZMod 15 // third x = true} = 10 := by decide +kernel
  have h₄ : Fintype.card {x : ZMod 15 // fourth x = true} = 14 := by decide +kernel
  rw [h₁, h₂, h₃, h₄]

end A000166.RoundSeven
