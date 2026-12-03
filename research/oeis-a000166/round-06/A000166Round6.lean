import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Eval

/-!
# A000166, round 6: a factor of 17 and three independent exponents

For all natural i, j, k and t, the derangement number at index
3 * (17^(1 + 166320*t) * 5^i * 7^j * 13^k)^2 + 1 is not a square.
Putting t = 0 gives exactly one factor of 17. The modular rules certify
that increasing the exponent of 17 by 166320 preserves every test.

This file is standalone. The signed recurrence, the Jacobi test at n−5
and the three-dimensional lifting argument are adapted from A000166.lean
in the research wiki of rafajero/open-math-agents. Numeric tables are
checked by the Lean kernel. Toolchain: Lean 4.33.1, Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace A000166.RoundSix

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

/-- A regra guarda os possíveis restos de αi+βj módulo d. Os campos
q, g, f certificam as identidades B = g^α, C = g^β e g^f = 1 módulo q.
Os inteiros squares e row codificam as tabelas do teste de quadrados. -/
private structure MixedRule where
  q : ℕ
  g : ℕ
  f : ℕ
  alpha : ℕ
  beta : ℕ
  d : ℕ
  keep : ℕ
  squares : ℕ
  row : ℕ

private def primeIndexAllowed (q row r : ℕ) : Bool :=
  row.testBit r && !(q == 11 && [0, 1, 2, 4, 7].contains r)

private def MixedRule.valid (R : MixedRule) (B C : ℕ) : Bool :=
  let g : ZMod R.q := R.g
  decide (0 < R.q) && decide (0 < R.f) && decide (R.d ∣ R.f) &&
    decide (g ^ R.alpha = (B : ZMod R.q)) && decide (g ^ R.beta = (C : ZMod R.q)) &&
    decide (g ^ R.f = 1) && checkedSquareRow R.q R.squares R.row &&
    (List.range R.f).all (fun k => R.keep.testBit (k % R.d) ||
      !primeIndexAllowed R.q R.row ((867 * (g ^ k).val + 1) % R.q))

private theorem coordinate_lift (x M t : ℕ) (hM : 0 < M) (ht : 0 < t) :
    ∃ k < t, x % M + M * k = x % (M * t) := by
  let y := x % (M * t)
  have hy : y < M * t := Nat.mod_lt _ (Nat.mul_pos hM ht)
  have hrem : y % M = x % M := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  refine ⟨y / M, (Nat.div_lt_iff_lt_mul hM).mpr (by simpa only [Nat.mul_comm t M] using hy), ?_⟩
  rw [← hrem]
  exact Nat.mod_add_div y M

private def roundIndex (i j k s : ℕ) : ℕ :=
  867 * (289 ^ (166320 * s) * (25 ^ i * 49 ^ j * 169 ^ k)) + 1

private theorem phase_stable (q s : ℕ)
    (h : (289 : ZMod q) ^ Nat.gcd 166320 (q - 1) = 1) :
    (289 : ZMod q) ^ (166320 * s) = 1 := by
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left 166320 (q - 1)
  have hm : 166320 * s = Nat.gcd 166320 (q - 1) * (b * s) :=
    (congrArg (· * s) hb).trans (Nat.mul_assoc _ _ _)
  rw [hm, pow_mul, h, one_pow]

/-! ### Três expoentes independentes para os fatores 5, 7 e 13 -/

/-- Para cada resto da forma αi+βj+γk, signatures guarda os incrementos
permitidos na etapa. Os triplos de dígitos aparecem em low e high, em dois
grupos para limitar o tamanho das tabelas. -/
private structure CubeRule where
  alpha : ℕ
  beta : ℕ
  gamma : ℕ
  d : ℕ
  signatures : ℕ
  low : ℕ
  high : ℕ
  deriving Lean.ToExpr

private structure CubeStage where
  factor : ℕ
  tests : List CubeRule
  deriving Lean.ToExpr

private def selectPlanes : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, bits =>
    (if bits.testBit 0 then p else 0) ||| selectPlanes ps (bits >>> 1)

private def CubeRule.childMask (R : CubeRule) (t i j k : ℕ) : ℕ :=
  let base := (R.alpha * i + R.beta * j + R.gamma * k) % R.d
  let bits := (R.signatures >>> (t * base)) % (2 ^ t)
  let cut := t / 2
  let width := t ^ 3
  let span := 2 ^ width - 1
  ((R.low >>> (width * (bits % 2 ^ cut))) &&& span) |||
    ((R.high >>> (width * (bits >>> cut))) &&& span)

private def commonMask (t i j k : ℕ) : List CubeRule → ℕ → ℕ
  | [], mask => mask
  | R :: rest, mask =>
    if mask = 0 then 0 else commonMask t i j k rest (mask &&& R.childMask t i j k)

private def checkSetBits (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, mask => mask == 0
  | fuel + 1, mask =>
    if mask = 0 then true else
      let b := mask.log2
      test b && checkSetBits test fuel (mask % (2 ^ b))

/-- Intersecta as máscaras de todos os testes da etapa e só visita os
triplos de dígitos que sobreviveram. Um plano esgotado deixa o caso aberto. -/
private def closedCube (M i j k : ℕ) : List CubeStage → Bool
  | [] => false
  | S :: rest =>
    let t := S.factor
    let mask := commonMask t i j k S.tests (2 ^ (t ^ 3) - 1)
    checkSetBits (fun b => closedCube (M * t) (i + M * (b / t / t))
      (j + M * (b / t % t)) (k + M * (b % t)) rest) (t ^ 3) mask

private structure CubeWitness where
  rule : MixedRule
  gamma : ℕ
  first : List ℕ
  last : List ℕ

deriving instance Lean.ToExpr for MixedRule
deriving instance Lean.ToExpr for CubeWitness

private def coversGroups (width groups : ℕ) (planes : List ℕ) : Bool :=
  (List.range (2 ^ planes.length)).all fun key =>
    let selected := selectPlanes planes key
    (selected &&& (groups >>> (width * key))) == selected

private def CubeRule.valid (P : CubeRule) (W : CubeWitness) (M t : ℕ) : Bool :=
  let R := W.rule
  let cut := t / 2
  R.valid 25 49 && decide ((R.g : ZMod R.q) ^ W.gamma = 169 ∧
      (289 : ZMod R.q) ^ Nat.gcd 166320 (R.q - 1) = 1) &&
    decide (P.alpha = R.alpha ∧ P.beta = R.beta ∧ P.gamma = W.gamma ∧ P.d = R.d) &&
    decide (R.d ∣ M * t) && decide (W.first.length = cut ∧ W.last.length = t - cut) &&
    ((List.range R.d).all fun h => (List.range t).all fun w =>
      !R.keep.testBit ((h + M * w) % R.d) || P.signatures.testBit (t * h + w)) &&
    ((List.range (t ^ 3)).all fun b =>
      let w := (P.alpha * (b / t / t) + P.beta * (b / t % t) + P.gamma * (b % t)) % t
      (if w < cut then W.first.getD w 0 else W.last.getD (w - cut) 0).testBit b) &&
    coversGroups (t ^ 3) P.low W.first && coversGroups (t ^ 3) P.high W.last

private theorem selectPlanes_hit (planes : List ℕ) (bits w b : ℕ)
    (hb : bits.testBit w = true) (hp : (planes.getD w 0).testBit b = true) :
    (selectPlanes planes bits).testBit b = true := by
  induction planes generalizing bits w with
  | nil => simp at hp
  | cons p ps ih =>
    cases w with
    | zero =>
      have h : p.testBit b = true := by simpa using hp
      simp [selectPlanes, hb, Nat.testBit_or, h]
    | succ w =>
      have hshift : (bits >>> 1).testBit w = true := by
        simpa only [Nat.testBit_shiftRight, Nat.add_comm 1 w] using hb
      have h := ih (bits >>> 1) w hshift (by simpa using hp)
      simp only [selectPlanes, Nat.testBit_or, h, Bool.or_true]

private theorem coversGroups_hit {width groups key w b : ℕ} {planes : List ℕ}
    (hc : coversGroups width groups planes = true) (hk : key < 2 ^ planes.length)
    (hw : key.testBit w = true) (hp : (planes.getD w 0).testBit b = true) :
    (groups >>> (width * key)).testBit b = true := by
  have h := List.all_eq_true.mp hc key (List.mem_range.mpr hk)
  simp only [beq_iff_eq] at h
  have eq := congrArg (fun v : ℕ => v.testBit b) h
  change ((selectPlanes planes key &&& (groups >>> (width * key))).testBit b) =
    (selectPlanes planes key).testBit b at eq
  simpa only [Nat.testBit_and, selectPlanes_hit planes key w b hw hp, Bool.true_and] using eq

private theorem checkSetBits_hit (test : ℕ → Bool) (fuel mask b : ℕ)
    (hc : checkSetBits test fuel mask = true) (hb : mask.testBit b = true) : test b = true := by
  induction fuel generalizing mask with
  | zero =>
    simp only [checkSetBits, beq_iff_eq] at hc
    simp [hc] at hb
  | succ fuel ih =>
    by_cases hz : mask = 0
    · simp [hz] at hb
    simp only [checkSetBits, if_neg hz, Bool.and_eq_true] at hc
    by_cases eq : mask.log2 = b
    · simpa only [eq] using hc.1
    have hlt : b < mask.log2 := by
      by_contra! h
      have hle : mask < 2 ^ b := (Nat.log2_lt hz).mp (by omega)
      rw [Nat.testBit_lt_two_pow hle] at hb
      contradiction
    apply ih _ hc.2
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and] using hb

private theorem MixedRule.three_logs (R : MixedRule) (γ i j k s a : ℕ)
    (hv : R.valid 25 49 = true) (hγ : (R.g : ZMod R.q) ^ γ = 169 ∧
      (289 : ZMod R.q) ^ Nat.gcd 166320 (R.q - 1) = 1)
    (hn : 5 < roundIndex i j k s)
    (he : Even (roundIndex i j k s))
    (hs : numDerangements (roundIndex i j k s) = a ^ 2) :
    R.keep.testBit ((R.alpha * i + R.beta * j + γ * k) % R.d) = true := by
  simp only [MixedRule.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hq, hf⟩, hd⟩, hα⟩, hβ⟩, hg⟩, hr⟩, ht⟩ := hv
  let n := roundIndex i j k s
  let e := R.alpha * i + R.beta * j + γ * k
  let g : ZMod R.q := R.g
  let : NeZero R.q := ⟨hq.ne'⟩
  have hnq : n % R.q = (867 * (g ^ (e % R.f)).val + 1) % R.q := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    dsimp only [n, roundIndex]
    push_cast
    rw [phase_stable R.q s hγ.2, one_mul]
    push_cast at hα hβ
    rw [ZMod.natCast_zmod_val, ← hα, ← hβ, ← hγ.1, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact congrArg (fun x : ZMod R.q => 867 * x + 1) (pow_eq_pow_mod e hg)
  have allowed : primeIndexAllowed R.q R.row (n % R.q) = true := by
    simp only [primeIndexAllowed, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp,
      beq_iff_eq, List.contains_eq_mem]
    refine ⟨checkedSquareRow_sound R.q R.squares R.row n a hq hr he hs, ?_⟩
    intro eq
    rw [eq]; simpa using offset_five_classes n a hn he hs
  have ok := List.all_eq_true.mp ht (e % R.f) (List.mem_range.mpr (Nat.mod_lt _ hf))
  change (R.keep.testBit (e % R.f % R.d) ||
    !(primeIndexAllowed R.q R.row ((867 * (g ^ (e % R.f)).val + 1) % R.q))) = true at ok
  rw [← hnq, allowed] at ok
  simpa only [Nat.mod_mod_of_dvd e hd, Bool.not_true, Bool.or_false] using ok

private def cubeLinear (a b c x y z : ℕ) := a * x + b * y + c * z

private theorem cubeLinear_lift (a b c i j k M t d x y z : ℕ) (hd : d ∣ M * t)
    (hx : i % M + M * x = i % (M * t)) (hy : j % M + M * y = j % (M * t))
    (hz : k % M + M * z = k % (M * t)) :
    (cubeLinear a b c (i % M) (j % M) (k % M) % d +
      M * (cubeLinear a b c x y z % t)) % d = cubeLinear a b c i j k % d := by
  have h1 := ((Nat.mod_modEq (cubeLinear a b c x y z) t).mul_left' M).of_dvd hd
  have h2 := ((Nat.mod_modEq i (M * t)).of_dvd hd).mul_left a
  have h3 := ((Nat.mod_modEq j (M * t)).of_dvd hd).mul_left b
  have h4 := ((Nat.mod_modEq k (M * t)).of_dvd hd).mul_left c
  have eq : cubeLinear a b c (i % M) (j % M) (k % M) + M * cubeLinear a b c x y z =
      cubeLinear a b c (i % (M * t)) (j % (M * t)) (k % (M * t)) := by
    rw [← hx, ← hy, ← hz]; unfold cubeLinear; ring
  exact (((Nat.mod_modEq _ d).add h1).trans (eq ▸ (h2.add h3).add h4))

private theorem CubeRule.hit (P : CubeRule) (W : CubeWitness) (M t i j k s a x y z cell : ℕ)
    (hv : P.valid W M t = true) (ht : 0 < t) (hb : cell < t ^ 3)
    (cx : cell / t / t = x) (cy : cell / t % t = y) (cz : cell % t = z)
    (hx : i % M + M * x = i % (M * t)) (hy : j % M + M * y = j % (M * t))
    (hz : k % M + M * z = k % (M * t))
    (hn : 5 < roundIndex i j k s)
    (he : Even (roundIndex i j k s))
    (hs : numDerangements (roundIndex i j k s) = a ^ 2) :
    (P.childMask t (i % M) (j % M) (k % M)).testBit cell = true := by
  simp only [CubeRule.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR, hγ⟩, hpar⟩, hdiv⟩, hlen⟩, hsig⟩, hplanes⟩, hlow⟩, hhigh⟩ := hv
  have hk := W.rule.three_logs W.gamma i j k s a hR hγ hn he hs
  obtain ⟨hα, hβ, hC, hD⟩ := hpar
  rw [← hα, ← hβ, ← hC, ← hD] at hk
  rw [← hD] at hdiv
  let base := cubeLinear P.alpha P.beta P.gamma (i % M) (j % M) (k % M) % P.d
  let w := cubeLinear P.alpha P.beta P.gamma x y z % t
  have hw : w < t := Nat.mod_lt _ ht
  have hdp : 0 < P.d := by
    have hf : 0 < W.rule.f := by
      simp only [MixedRule.valid, Bool.and_eq_true, decide_eq_true_eq] at hR
      exact hR.1.1.1.1.1.1.2
    have hd' : W.rule.d ∣ W.rule.f := by
      simp only [MixedRule.valid, Bool.and_eq_true, decide_eq_true_eq] at hR
      exact hR.1.1.1.1.1.2
    rw [hD]; exact Nat.pos_of_dvd_of_pos hd' hf
  have hsig' := List.all_eq_true.mp (List.all_eq_true.mp hsig base
    (List.mem_range.mpr (by rw [← hD]; exact Nat.mod_lt _ hdp))) w (List.mem_range.mpr hw)
  have hkeep : W.rule.keep.testBit ((base + M * w) % W.rule.d) = true := by
    rw [← hD, show (base + M * w) % P.d = cubeLinear P.alpha P.beta P.gamma i j k % P.d from
      cubeLinear_lift _ _ _ _ _ _ M t _ _ _ _ hdiv hx hy hz]
    exact hk
  rw [hkeep] at hsig'
  have hplane := List.all_eq_true.mp hplanes cell (List.mem_range.mpr hb)
  simp only [cx, cy, cz] at hplane
  change (if w < t / 2 then W.first.getD w 0 else W.last.getD (w - t / 2) 0).testBit cell = true at hplane
  let bits := (P.signatures >>> (t * base)) % (2 ^ t)
  have hsbit : bits.testBit w = true := by
    simp only [bits, Nat.testBit_mod_two_pow, decide_eq_true hw, Bool.true_and, Nat.testBit_shiftRight]
    exact hsig'
  have widthbit : (2 ^ (t ^ 3) - 1).testBit cell = true := by simpa using hb
  change (((P.low >>> (t ^ 3 * (bits % 2 ^ (t / 2)))) &&& (2 ^ (t ^ 3) - 1)) |||
    ((P.high >>> (t ^ 3 * (bits >>> (t / 2)))) &&& (2 ^ (t ^ 3) - 1))).testBit cell = true
  simp only [Nat.testBit_or, Nat.testBit_and, widthbit, Bool.and_true, Bool.or_eq_true]
  by_cases h : w < t / 2
  · left
    apply coversGroups_hit hlow (by rw [hlen.1]; exact Nat.mod_lt _ (by positivity)) (w := w)
    · simpa only [Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and] using hsbit
    · simpa only [if_pos h] using hplane
  · right
    apply coversGroups_hit hhigh (w := w - t / 2)
    · rw [hlen.2, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity),
        ← pow_add, Nat.sub_add_cancel (Nat.div_le_self _ _)]
      exact Nat.mod_lt _ (by positivity)
    · simpa only [Nat.testBit_shiftRight, Nat.add_sub_of_le (by omega : t / 2 ≤ w)] using hsbit
    · simpa only [if_neg h] using hplane

private inductive CheckedCubeRules (M t : ℕ) : List CubeRule → List CubeWitness → Prop
  | nil : CheckedCubeRules M t [] []
  | cons {P W ps ws} : P.valid W M t = true → CheckedCubeRules M t ps ws →
      CheckedCubeRules M t (P :: ps) (W :: ws)

private theorem CheckedCubeRules.witness {M t : ℕ} {ps : List CubeRule} {ws : List CubeWitness}
    (hv : CheckedCubeRules M t ps ws) {r : CubeRule} (hr : r ∈ ps) :
    ∃ w : CubeWitness, r.valid w M t = true := by
  induction hv with
  | nil => simp at hr
  | cons h _ ih =>
    rcases List.mem_cons.mp hr with rfl | htail
    · exact ⟨_, h⟩
    · exact ih htail

private inductive CheckedCubePlan : ℕ → List CubeStage → Prop
  | nil {M} : CheckedCubePlan M []
  | cons {M S rest ws} : 0 < S.factor → CheckedCubeRules M S.factor S.tests ws →
      CheckedCubePlan (M * S.factor) rest → CheckedCubePlan M (S :: rest)

private theorem commonMask_hit (t i j k cell : ℕ) (ps : List CubeRule) (mask : ℕ)
    (hinit : mask.testBit cell = true)
    (hp : ∀ P ∈ ps, (P.childMask t i j k).testBit cell = true) :
    (commonMask t i j k ps mask).testBit cell = true := by
  induction ps generalizing mask with
  | nil => exact hinit
  | cons P rest ih =>
    have hm : mask ≠ 0 := by intro h; simp [h] at hinit
    rw [commonMask, if_neg hm]
    apply ih
    · simp only [Nat.testBit_and, hinit, hp P List.mem_cons_self, Bool.and_self]
    · exact fun Q hQ => hp Q (List.mem_cons_of_mem _ hQ)

private theorem digit_pair (x y s t : ℕ) (hx : x < s) (hy : y < t) :
    x * t + y < s * t ∧ (x * t + y) / t = x ∧ (x * t + y) % t = y := by
  have ht : 0 < t := by omega
  refine ⟨?_, ?_, ?_⟩
  · calc
      x * t + y < x * t + t := Nat.add_lt_add_left hy _
      _ = (x + 1) * t := (Nat.succ_mul x t).symm
      _ ≤ s * t := Nat.mul_le_mul_right t hx
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hy, Nat.zero_add]
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hy]

private theorem square_leaves_cube_open (i j k s a : ℕ)
    (hn : 5 < roundIndex i j k s)
    (he : Even (roundIndex i j k s))
    (hs : numDerangements (roundIndex i j k s) = a ^ 2)
    {M : ℕ} {plan : List CubeStage} (cert : CheckedCubePlan M plan) (hm : 0 < M) :
    closedCube M (i % M) (j % M) (k % M) plan ≠ true := by
  induction cert with
  | nil => simp [closedCube]
  | @cons M S rest ws ht hr _ ih =>
    obtain ⟨x, cx, hx⟩ := coordinate_lift i M S.factor hm ht
    obtain ⟨y, cy, hy⟩ := coordinate_lift j M S.factor hm ht
    obtain ⟨z, cz, hz⟩ := coordinate_lift k M S.factor hm ht
    let t := S.factor
    let cell := (x * t + y) * t + z
    obtain ⟨hxy, hdx, hmy⟩ := digit_pair _ _ _ _ cx cy
    obtain ⟨hcell, hdiv, hmod⟩ := digit_pair _ _ _ _ hxy cz
    have hb : cell < t ^ 3 := by simpa only [cell, t, pow_succ, pow_zero, one_mul] using hcell
    have hcx : cell / t / t = x := by rw [show cell / t = x * t + y from hdiv]; exact hdx
    have hcy : cell / t % t = y := by rw [show cell / t = x * t + y from hdiv]; exact hmy
    have hmask := commonMask_hit t (i % M) (j % M) (k % M) cell S.tests (2 ^ (t ^ 3) - 1)
      (by simpa using hb) (fun P hP => by
        obtain ⟨W, hw⟩ := hr.witness hP
        exact P.hit W M t i j k s a x y z cell hw ht hb hcx hcy hmod hx hy hz hn he hs)
    intro eq
    have hc := checkSetBits_hit _ (t ^ 3) _ cell eq hmask
    change closedCube (M * t) (i % M + M * (cell / t / t)) (j % M + M * (cell / t % t))
      (k % M + M * (cell % t)) rest = true at hc
    rw [hcx, hcy, hmod, hx, hy, hz] at hc
    exact ih (Nat.mul_pos hm ht) hc

private theorem checkSetBits_all (test : ℕ → Bool) (fuel mask : ℕ) (hm : mask < 2 ^ fuel)
    (hall : ∀ b, mask.testBit b = true → test b = true) : checkSetBits test fuel mask = true := by
  induction fuel generalizing mask with
  | zero =>
    have hz : mask = 0 := by simpa using hm
    simp only [checkSetBits, hz, beq_self_eq_true]
  | succ fuel ih =>
    by_cases hz : mask = 0
    · simp [checkSetBits, hz]
    simp only [checkSetBits, if_neg hz, Bool.and_eq_true]
    refine ⟨hall _ (Nat.testBit_log2 hz), ih _ ?_ ?_⟩
    · have hlog : mask.log2 ≤ fuel := Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr hm)
      exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hlog)
    · intro b h
      rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at h
      exact hall b h.2

private theorem commonMask_le (t i j k : ℕ) (ps : List CubeRule) (mask : ℕ) :
    commonMask t i j k ps mask ≤ mask := by
  induction ps generalizing mask with
  | nil => exact Nat.le_refl _
  | cons P rest ih =>
    by_cases hz : mask = 0
    · simp [commonMask, hz]
    rw [commonMask, if_neg hz]
    exact (ih _).trans Nat.and_le_left

private theorem closedCube_of_cells (S : CubeStage) (M i j k : ℕ) (rest : List CubeStage)
    (hc : ∀ b < S.factor ^ 3,
      (commonMask S.factor i j k S.tests (2 ^ (S.factor ^ 3) - 1)).testBit b = true →
      closedCube (M * S.factor) (i + M * (b / S.factor / S.factor))
        (j + M * (b / S.factor % S.factor)) (k + M * (b % S.factor)) rest = true) :
    closedCube M i j k (S :: rest) = true := by
  let width := S.factor ^ 3
  let mask := commonMask S.factor i j k S.tests (2 ^ width - 1)
  have hm : mask < 2 ^ width := by
    have h := commonMask_le S.factor i j k S.tests (2 ^ width - 1)
    change mask ≤ 2 ^ width - 1 at h
    have hp : 0 < 2 ^ width := by positivity
    omega
  apply checkSetBits_all _ width mask hm
  intro b hb
  apply hc b _ hb
  by_contra! h
  have bad := Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) h))
  rw [bad] at hb
  contradiction

/-- Dados do certificado. As tabelas maiores são reconstruídas a partir
destes oito inteiros e depois verificadas pelo kernel. -/
private structure CubeSeed where
  q : ℕ
  g : ℕ
  f : ℕ
  alpha : ℕ
  beta : ℕ
  gamma : ℕ
  d : ℕ
  keep : ℕ

private def cubePlanes (s : CubeSeed) (t : ℕ) : List ℕ :=
  (List.range t).map fun w => (List.range (t ^ 3)).foldl (fun mask b =>
    let r := (s.alpha * (b / t / t) + s.beta * (b / t % t) + s.gamma * (b % t)) % t
    if r = w then mask ||| (1 <<< b) else mask) 0

private def packedGroups (width : ℕ) (planes : List ℕ) : ℕ :=
  (List.range (2 ^ planes.length)).foldl (fun word key =>
    word ||| (selectPlanes planes key <<< (width * key))) 0

private def CubeSeed.makeRule (s : CubeSeed) (M t : ℕ) : CubeRule :=
  let signatures := (List.range s.d).foldl (fun acc h =>
    let col := (List.range t).foldl (fun bits w =>
      if s.keep.testBit ((h + M * w) % s.d) then bits ||| (1 <<< w) else bits) 0
    acc ||| (col <<< (t * h))) 0
  let planes := cubePlanes s t
  ⟨s.alpha, s.beta, s.gamma, s.d, signatures,
    packedGroups (t ^ 3) (planes.take (t / 2)), packedGroups (t ^ 3) (planes.drop (t / 2))⟩

private def CubeSeed.makeWitness (s : CubeSeed) (t : ℕ) : CubeWitness :=
  let squares := (List.range s.q).foldl (fun bits z => bits ||| (1 <<< (z ^ 2 % s.q))) 0
  let row := ((List.range s.q).foldl (fun (state : ℕ × ℕ) j =>
    ((1 + s.q - ((j + 1) * state.1) % s.q) % s.q,
      if squares.testBit state.1 then state.2 ||| (1 <<< j) else state.2)) (1 % s.q, 0)).2
  let planes := cubePlanes s t
  ⟨⟨s.q, s.g, s.f, s.alpha, s.beta, s.d, s.keep, squares, row⟩,
    s.gamma, planes.take (t / 2), planes.drop (t / 2)⟩

private def makeCubeStage (M t : ℕ) (seeds : List CubeSeed) : CubeStage :=
  ⟨t, seeds.map fun s => s.makeRule M t⟩

private def cubeSeeds5 : List CubeSeed :=
  [⟨11, 4, 5, 4, 2, 1, 5, 0x19⟩]

private def cubeStage5 : CubeStage := eval% makeCubeStage 1 5 cubeSeeds5

private def cubeWitnesses5 : List CubeWitness :=
  eval% cubeSeeds5.map (fun s => s.makeWitness 5)

private def cubeSeeds15 : List CubeSeed :=
  [⟨31, 9, 15, 5, 13, 11, 15, 0x5f8d⟩,
   ⟨61, 4, 30, 22, 19, 10, 15, 0x67d3⟩,
   ⟨181, 4, 90, 66, 15, 74, 15, 0x7ff7⟩]

private def cubeStage15 : CubeStage := eval% makeCubeStage 5 3 cubeSeeds15

private def cubeWitnesses15 : List CubeWitness :=
  eval% cubeSeeds15.map (fun s => s.makeWitness 3)

private def cubeSeeds105 : List CubeSeed :=
  [⟨29, 16, 7, 4, 6, 2, 7, 0xd⟩,
   ⟨43, 9, 21, 4, 14, 11, 21, 0x67199⟩,
   ⟨211, 4, 105, 27, 34, 39, 105, 0x1bcf686556d64bcae68ba0e880d⟩,
   ⟨71, 49, 35, 28, 1, 4, 35, 0x45a25c3e7⟩,
   ⟨421, 4, 210, 68, 156, 63, 105, 0x1b7ff1fef5fcbcfdfeeeff5bbff⟩,
   ⟨631, 9, 315, 261, 269, 191, 105, 0x1ff3fdeffffdfffff7fffffbffe⟩,
   ⟨281, 9, 140, 46, 42, 9, 35, 0x7ff7ffffd⟩,
   ⟨127, 9, 63, 24, 52, 31, 21, 0x17ffff⟩,
   ⟨379, 4, 189, 144, 155, 124, 21, 0x1fff7f⟩,
   ⟨2521, 328, 630, 345, 578, 166, 105, 0x1ffffffffffffffffefffff7fff⟩]

private def cubeStage105 : CubeStage := eval% makeCubeStage 15 7 cubeSeeds105

private def cubeWitnesses105 : List CubeWitness :=
  eval% cubeSeeds105.map (fun s => s.makeWitness 7)

private def cubeSeeds210 : List CubeSeed :=
  [⟨61, 4, 30, 22, 19, 10, 30, 0x2388a4c2⟩,
   ⟨421, 4, 210, 68, 156, 63, 210, 0x32f263fd2bb9583a1dc5d8975aa37fd14470a41ce4f62c9f5816e⟩,
   ⟨281, 9, 140, 46, 42, 9, 70, 0x37abd7bfeb6f47ffdd⟩,
   ⟨2521, 328, 630, 345, 578, 166, 210, 0x3d7ffaffeeafffff7dfafeeffabfd37ffbf9fffe757afffff7fff⟩,
   ⟨113, 9, 56, 27, 8, 22, 14, 0x2fff⟩,
   ⟨181, 4, 90, 66, 15, 74, 30, 0x3f7bffb7⟩,
   ⟨241, 49, 120, 18, 1, 47, 30, 0x2fff7fff⟩,
   ⟨337, 100, 168, 33, 150, 16, 42, 0x3fff7fff7ff⟩]

private def cubeStage210 : CubeStage := eval% makeCubeStage 105 2 cubeSeeds210

private def cubeWitnesses210 : List CubeWitness :=
  eval% cubeSeeds210.map (fun s => s.makeWitness 2)

private def cubeSeeds420 : List CubeSeed :=
  [⟨281, 9, 140, 46, 42, 9, 140, 0x9a8f1ceca4a911b2375099294e26f07df5c⟩,
   ⟨41, 36, 20, 2, 19, 11, 20, 0xdd7bb⟩,
   ⟨113, 9, 56, 27, 8, 22, 28, 0x3ffe67d⟩,
   ⟨337, 100, 168, 33, 150, 16, 84, 0xfff5f399fbfdfe7bdf2be⟩,
   ⟨241, 49, 120, 18, 1, 47, 60, 0xbbedf7feba77ecf⟩,
   ⟨73, 25, 36, 1, 33, 23, 12, 0xeff⟩,
   ⟨97, 25, 48, 1, 31, 25, 12, 0xbff⟩,
   ⟨3361, 484, 1680, 366, 220, 815, 420, 0xffffffdfbbfffff7fdbfffffbfbdbfffff7fffbffffffefefbffdffffffffffffffefffffffffffffff7deffbdffffef6fffffdef⟩,
   ⟨673, 25, 336, 1, 150, 296, 84, 0xffff7efffffff9fffffff⟩,
   ⟨601, 49, 300, 250, 1, 270, 60, 0xffb7fffffffffff⟩,
   ⟨2017, 25, 1008, 1, 814, 707, 84, 0xfffffffffffffffffffef⟩,
   ⟨7561, 169, 3780, 458, 1570, 1, 420, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbffffffff⟩]

private def cubeStage420 : CubeStage := eval% makeCubeStage 210 2 cubeSeeds420

private def cubeWitnesses420 : List CubeWitness :=
  eval% cubeSeeds420.map (fun s => s.makeWitness 2)

private def cubeSeeds1260 : List CubeSeed :=
  [⟨127, 9, 63, 24, 52, 31, 63, 0xf3aa4cb8eb0256b⟩,
   ⟨2521, 328, 630, 345, 578, 166, 630, 0x3d32d2696a8fb5784c6218e782acd25f32d9fd40247a639d61f9fc43fe2dea81f2f0dc3a2f33fc858452fc803175881281d4b95283c45c84ea62a28150550c6295a27117cebb907ba751abb7af3952⟩,
   ⟨181, 4, 90, 66, 15, 74, 90, 0x296b4fb4c46dc6ca7709133⟩,
   ⟨631, 9, 315, 261, 269, 191, 315, 0x3285d71f97e69c371eb20604fbabc47a0bfffbce6fcdf7fff28217d0a5e806d57eef96367fa3f52⟩,
   ⟨73, 25, 36, 1, 33, 23, 36, 0xee063f4f9⟩,
   ⟨19, 4, 9, 7, 6, 5, 9, 0x16e⟩,
   ⟨1009, 121, 504, 190, 284, 357, 252, 0xfdff6f1ef5de295fffcf9e9faecd7fbafddfcdff0f9fdfffbe58eab67f37ba7⟩,
   ⟨37, 4, 18, 5, 14, 11, 18, 0x3eede⟩,
   ⟨271, 36, 135, 35, 7, 30, 45, 0x1d7eedfafffc⟩,
   ⟨757, 4, 378, 139, 124, 356, 126, 0x3fb7fcfe7efd7ffffbfdcfe8ff7ffedf⟩,
   ⟨7561, 169, 3780, 458, 1570, 1, 1260, 0xcff6df7fbffffffff9ed7ffc0ffdefff9fff5f97fdffeffff5ffff3ff77dbfff73ffabbeff7cae7fffdffeefffdfeacf9ffffffff7f77fdfbfffdbfefffd6effbffffbffbf6efffffff6f7ffffbbfffffbeedfffd9bb6fbffff7fffbfe93fdff7fff3f7ffbfbdfffafffffffbbffdbffbfed7dfffbdfff7fffeefafff77effffff7fffd7fbefdfdd77b7fefbf9ef9f9f79f7fffff7aeffbfffbffebefff⟩,
   ⟨541, 4, 270, 226, 258, 133, 90, 0x3faffbff7ff7ef7feffdfef⟩,
   ⟨379, 4, 189, 144, 155, 124, 63, 0x7ffd76ffedfffb7f⟩,
   ⟨2017, 25, 1008, 1, 814, 707, 252, 0xfeffdfeffcff7fffff7eff7de1fffbffffdeffffefffefffffffffffdffff6f⟩,
   ⟨433, 25, 216, 1, 149, 58, 36, 0xfdfffffff⟩,
   ⟨1801, 121, 900, 242, 92, 211, 180, 0xfdffffffffffffffffffffefffffbffffffffffffbfff⟩,
   ⟨2161, 529, 1080, 1018, 565, 272, 180, 0xffffffffffffffffbffdfffffffffffffffbfffffffff⟩]

private def cubeStage1260 : CubeStage := eval% makeCubeStage 420 3 cubeSeeds1260

private def cubeWitnesses1260 : List CubeWitness :=
  eval% cubeSeeds1260.map (fun s => s.makeWitness 3)

private def cubeSeeds2520 : List CubeSeed :=
  [⟨113, 9, 56, 27, 8, 22, 56, 0x2f9a42111e425d⟩,
   ⟨241, 49, 120, 18, 1, 47, 120, 0x91cc471e9a77ccd3aa1f6e2b016a03⟩,
   ⟨1009, 121, 504, 190, 284, 357, 504, 0xdc9f2302f5c629199f071a83acc97f8aeddf48f40b8756d9101888a022049a339746f1e4418295f77ca9c9c8ecd3db0bd51857f0d9b8dafbe48ea365f37207⟩,
   ⟨337, 100, 168, 33, 150, 16, 168, 0xe484f39979817a721f236fff1f389d27cec39d608e⟩,
   ⟨673, 25, 336, 1, 150, 296, 168, 0xffbf549f6bffe9bfcefdb745f3eefdefd19ffbf5ff⟩,
   ⟨2017, 25, 1008, 1, 814, 707, 504, 0x66b7dbefbccb3f9f9c5e7f7961ff7bfeff8a3fffeeffeffff7fbfe7898bec6ffefacfe7fcfe6effff7ebe7de0d5c295e8dcfbefa73eefbf7afee9bf57f7f2f⟩,
   ⟨3361, 484, 1680, 366, 220, 815, 840, 0xfa9affd9b3fd7f77edbe6fbfbfb5ae9bff757fb77ebff09e6afddfdbfab9ff7fefee7dfd9fef1ff9f77382fbbdfebfc36ffdef9ca7fff5ecfbbffffc635bdbfd1bfacbfffd66fba8dddf95efab3fbde7efd7ef7bf5dbae77effffe39f6ff6def79dfd6f6f678fffdef⟩,
   ⟨2161, 529, 1080, 1018, 565, 272, 360, 0xf7ffdbf6ffbfbfbebdbdffffffdfeffffdfb7f7fffbfcaffff7bfffdf7fffafdceffffff757fffffbf7efff5ef⟩,
   ⟨97, 25, 48, 1, 31, 25, 24, 0xbfbbdf⟩,
   ⟨433, 25, 216, 1, 149, 58, 72, 0xfdbffff9ff5f7fffff⟩,
   ⟨2801, 9, 1400, 864, 840, 663, 280, 0xfffffffffffffbfffffffffffffffffffffefffffffff7fbfffffffffffffffffff7ff⟩,
   ⟨577, 25, 288, 1, 197, 179, 72, 0xffffffffffffff7fff⟩]

private def cubeStage2520 : CubeStage := eval% makeCubeStage 1260 2 cubeSeeds2520

private def cubeWitnesses2520 : List CubeWitness :=
  eval% cubeSeeds2520.map (fun s => s.makeWitness 2)

private def cubeSeeds5040 : List CubeSeed :=
  [⟨3361, 484, 1680, 366, 220, 815, 1680, 0x5a1afb59b0d93f500dbe4d38a1a1ae0a1a451aa77227601c483cdf0380204f4fa2407dbc0bae02d0b553805895ee2ec20bf5e418205bd4e8b38e77c863198bbd0bba4bfdb4247b88540f15a9291f14a1af556f43e453a2670b1fba1966bf684779c79234e0704cfda7a090fcc9237d4767ed1062a7be15209bff7465131cbff09e2ac502dafab9bc3ecfae21c59dcd1d69c36382b3389ab343653c8b9487acb56c7abf8c3c6242d95d1aca825bd962c1a889d980ee8b2fb9e744d2ea79d5c92e11eeeb5e20f4e34def411ac6f61628ff54ed⟩,
   ⟨673, 25, 336, 1, 150, 296, 336, 0xfbbe54166bdf61b60e3d9745f38acc87408f30d5466f29148f0025c81dcad4b34081e6fdecd111cb75bd⟩,
   ⟨2017, 25, 1008, 1, 814, 707, 1008, 0x60331b2bb84a3f9994181b70407759eefc023bd8886beaf9b5f11e38902ac6b9c380ee75cb66eebef7abe2da0d5421180c0a9efa52e652e3a7ee9bf4697c294686c3e4a4c9368e0c4e6c29619a6358ef8804bfeef44d2e67eafe781894c4eeee2cb66e04a621fda3e0c5ce0d58094689c724ba61ecab9728481af5371b07⟩,
   ⟨97, 25, 48, 1, 31, 25, 48, 0xbebb959713df⟩,
   ⟨577, 25, 288, 1, 197, 179, 144, 0xf63ffffdfffadf77f75fe7ffeb41dff37f5f⟩]

private def cubeStage5040 : CubeStage := eval% makeCubeStage 2520 2 cubeSeeds5040

private def cubeWitnesses5040 : List CubeWitness :=
  eval% cubeSeeds5040.map (fun s => s.makeWitness 2)

private def cubeSeeds55440 : List CubeSeed :=
  [⟨991, 36, 495, 199, 404, 491, 495, 0x41f0ba5e5e5206eb467b2ae27bbdc838ad31cb28f3153bf082c4c152828d38801b4300b28b1a5e781ba6034931b1044db8c802086b3568083074d3b93d52⟩,
   ⟨331, 9, 165, 71, 81, 145, 165, 0x1e7a4e1887b32504fb9cc1b1095a03766b37a8a88⟩,
   ⟨7393, 25, 3696, 1, 802, 1464, 3696, 0x741df7647c93d30a24932277a27ab6787de952082abec7e18d455f650ed69aff62dc43f26ea09d3caf18ab3e6a0af3067c248b674d144a3939ab1adfe582b337acbb4bfc890957ff6ab4544e8db6836eb5cdb0600b50fcf4d52b65603ab4ed4dd2c104cc2aaf07b8abb72d0aeb812342523c211ccdce48ffe9b43b2d6634894acf270d841441d35250a514ba859035407c52a36375bc4f3b3d1aafc830f2579fa690f7d60c6a4a5b9d68905e64226dd39f120f44015f5f01013b59f6a51325abc6de2906ab6a191d6bb3ff6fb1a6962d6c00c88a9fc902e758148bbde39ca664aa17601e2657b1c3f0bc24e81e296695e708b1d240c598033d528efbc01d3ba5c7fbed501ecb28cd44ef2fa6b9f8db1af5d5fa1e6b5a4232b761f729405516061918dbdf69eaf7b9c32499b2a8f0a2baf73a94a7e5e3877101a2f5b3f97f9852fac4c24aec0c8a9c53df4331259ba7f73065de055d93013d4455f06acfc5774fa3edd79d4290eb8c2710f2cacbd0383c67a44d9196fa083604831b4a50a85d7b010eb6746201d2b0e7224f700b08bb6d39d887d45d1a2cc1a7d9f5176ae0c74dfff078acf9e3049bea7b42639cb536b1384feb644139e211e77644e65f47e7f7a15832f428b3d0020a2579dd32cf⟩,
   ⟨1321, 169, 660, 442, 565, 1, 660, 0x7602fae7a3cfca51d96d5ee176fd740239f42be596025b01199a3233f7dc64199ad1f391e37892fe2e8bdd3c52ec0b10cacd5fdbc186a1a35ad25e2b993b070cb078fa31a80364081bf286b1d6a3558791378⟩,
   ⟨881, 9, 440, 62, 231, 166, 440, 0x16fbea1d585af6bc6be80327a7888840f20c52ad914f6f35adea87c555dccdb4168e50634599554f37c8d845f8d99b8b795b50b42d1791⟩,
   ⟨5281, 49, 2640, 1920, 1, 1080, 2640, 0xfc265fdd9ecfa913a241defdbfdcf630c9b1e8c9e5bd22b74e2460901732c21f6a1c3146d98575e141de9f1e589fcfb1bd139ca0d58c6340fa54c1badb307e30650ff41c28648d2e0972915e26948d9921e630ca30e8ef72d6ccbb37b404c3b871ce1118578fd559126e66cc6e3877dbcc44fd1f063d74853a95ed8ed276764c2e2baa2a9badb4c228c6ba11a78788e6244b30cbfb890eacbdde97f2f694fcb033fa5cbd699bbc91b8bc2ef96d2528d9b7928bc14459a1a7c4ff8b245369ae470a3973c1308f35e7f45712dd9e6803e8917385cfb822f0bb3cad934eeeb1828739fe33f0f1278f26424eaf4d5ae5b73fba0db9d1887fe0cf12278015ad9768250de4886e7f14134da0f4a1df6b2aebf267e9d5edd604693ab8814fb7b792520c08209731909ee146e60598082434d55db34c451500ee519041f8bc7317e78b048bb280afab7354c6e51c⟩,
   ⟨397, 25, 198, 1, 131, 101, 198, 0x18b7aed0fa6bd6e24ddb88733234624289d44116eff484f9c9⟩,
   ⟨617, 9, 308, 13, 142, 277, 308, 0x402c5b3eff8f3979a0d76c38322f9359411d877f4cd267bb5fa50f2b7ce4e292a4b90856c4a07⟩,
   ⟨3169, 49, 1584, 1366, 1, 736, 1584, 0x2761cf4726fe2f159b4ed6307194745f5c2d0e2e3f554a6cb523796a7bf58d67b9f5f42ac98471af2cfd88bc94d0162fb64f51cfab39b57c4040c4a6617096b3ca047f0ae7c02f2a46d321c9b415b7947aaa21d868b6726aba19276da79705d7a55a4461b8366fcd8a92068325d6823209d20bedf74dee0a87b7464c8a97efded01a2901de0424d7ebd1f72939b14fdfd682717afee146264611b6e6d960ebd44ad6e7f268cc0f74edcae6a98ff6a92e3364252b5d4ab624c80983e6129b24ad47fcedffbe5d⟩,
   ⟨4621, 4, 2310, 1354, 306, 935, 2310, 0x257e52f975dfb0f0febf26115a890f588113198db811ef7b5c790223ef85702a036685700cb8f27a798db793889ec34bc3ca9c7279c658820446c33cf6ef679541824579c533bd3f89ec74e5c45be7b7743d9589ab5ccfea1d223807d67c250ff80f244aa3e635d9c4bc5d5c8fd4d2c74b6a4eca36e36c6ecbe24a0f1777fe6d489d106c97a35468edb1d8b42c664960ee08dba2d4d22a272b50d092715952311b27005987ad956e33bf9dc170ccf32e71d5a67d6396f3e982646f93a05e8537f7020b8c8b8e4f1617d8d6f7a375c2cbb5dd5d00df81296ec8f1c33957ad8850f9976934df9ba9b14b70f95b2e1b37f6a6e8f379eed799c384645a555b7f87e10c86f8c8bcb5750f4ef15e5a9762a88442e155f5b76cee3b7b0d92a3ff0af0e16c⟩,
   ⟨463, 9, 231, 125, 153, 55, 231, 0x5557892713d56b264d6c66c681e26fd46fbcd2ff609006d0258fcdabbd⟩,
   ⟨3697, 25, 1848, 1, 556, 645, 1848, 0xf7196ad74b8074f95c271e0abf424f8107ff6ed55f5e8fbc558d9e466bae4913a872a7b3de9adf1455fb4571a633e8b13159af981f3fa969bebae0afe8efdc4c4f6f03d5d945f2bf550eed7c5a755b2aa599a0702ac82d18c8112805fd43a8e8a46829e4d352791fccc1e22db5fa95e41b51922cb2e940c13ee9dc84632d9807a53b7afbd1538afa756416094f853bd5af8c7ccd0525bebada7fe1071d1df5f8c38e857dd06d40f0459660ff9403593921c94eca37d9d9bc270d0e8d9f1d615ca926abf75e253a022499d39d1cf74abbdf87ee299be113695a0eb97bbe68f00453c969c7d47e95⟩,
   ⟨89, 9, 44, 26, 37, 23, 44, 0x4731d2aa9f9⟩,
   ⟨2311, 9, 1155, 833, 588, 782, 1155, 0xc6997011d432e8d8fa5add7e70b33d1ecfff9899d9ac230e51c903f549a9fabc651c436c7cee455f8cf3fa1f1703febf7fb6db34e408b87be6fd0319768aec0d6e37aa811cca5d7751d6be00d39343eeebf4304320ce94b17af5789d2c4967ada84d6a7707e7c1e1c9b3d919be3cefa4ca14e552fa33793caeeab1a6adfb46a3b301dd9143d907366f945cb84e94b341⟩,
   ⟨199, 9, 99, 39, 43, 73, 99, 0x1f50459a79bbd68d89359ee63⟩,
   ⟨353, 9, 176, 133, 99, 161, 176, 0xf7e2a2e4481bfb47cd3806f76ca476af3c4acf7fe93⟩,
   ⟨661, 4, 330, 38, 135, 303, 330, 0x6b3ec4e72cac311857bcd59f68497d972fa2b4d0b69d226e62c3e937fcd98a452d6db7fedfdffabda4⟩,
   ⟨23, 2, 11, 1, 8, 3, 11, 0x2bb⟩,
   ⟨67, 4, 33, 15, 23, 19, 33, 0x1f99b7b37⟩,
   ⟨6337, 100, 3168, 2751, 1590, 187, 1584, 0x4bfefdb5fff7e7fff7ddee7fdfffef6d77deeaeeecd1fbe7fdf7b7ffdfbe373ffbbeb7ff6fefffed7fdffbf6ffffbdf3cbebcdf9f7f77dfb77badfebefb4bd7bafddbbffbd4737fdd9f778dfe6dff5efb3d3d9ebedaf9ff6bbaef75ad9a717eef6ef59edfdf5fffbbf7fb5f5bfd9dfdefffd7bc537fdebb7f7f3de6ef28b6eddef9db5c7dfff3f7fbdbf79ffdfdfdc5af9a7ffdb2ed0f7ff04b7efffffffae4fedcf5afff9bf6ff3efd5a9e3fc4b1ad3ffffd069fddf77be7fd7dedfafbddff7fdbffef9fbf5⟩,
   ⟨4159, 9, 2079, 539, 1288, 895, 693, 0x1bbfbfdfffffffffbfd7fedff7fbfffff7ffdbe9fff7ff7fffffff37ebbfffffea9ffd7ffe77ffdfffffbbfffedeffffffd7bb9dfbff6edfabdffbfbbbffffebf7ff9f7fdfdffffb7fffffff6b6f7ffffe7bffbff6ff9f⟩,
   ⟨8317, 36, 4158, 3789, 2628, 3610, 1386, 0x3feffdcfffffdf7d7fffffff7fffb7effffffcffffbfd7f776f7ebfbffffb7ffeffffcfbbff7fffffffefebfdffdf7ffd7ffffeffff7fbffdfffffffb7fef6fffffffbfbbb7fffdf5bfffefffffddf9dbeffdfbbff7d6f7ebfdffd7fff7ffbdffdffbffff77fffff7affffbffdbdfbe5fffbfffefffbff797feffbfefffffff37e77f5fefff7ff7d3fffffffdefffefffb9fffb7fffdfcffbe7fd75dfffff7e7ffbf7ffffdff7ffb6bff6efbdff⟩,
   ⟨2971, 100, 1485, 1054, 447, 766, 495, 0x57ff7fffdfffff7bfff7ffffdf8ffffffeef7fdeffffff2fff7f96fffbf77ffdfeff7fffffeff5fffdffefbfdfff7fdfd6bffeffffdfdfffdd777dbf5fff⟩,
   ⟨2377, 25, 1188, 1, 308, 511, 396, 0xfffffefd77efef7ffff7bfffffbfffdfffdffebfffebfbfdfbdfffffffbefeefffffffffdebffeff7ffebc7dfffcffffbf9⟩,
   ⟨6469, 4, 3234, 1168, 2714, 1529, 462, 0x3ffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffff⟩]

private def cubeStage55440 : CubeStage := eval% makeCubeStage 5040 11 cubeSeeds55440

private def cubeWitnesses55440 : List CubeWitness :=
  eval% cubeSeeds55440.map (fun s => s.makeWitness 11)

private def cubeSeeds166320 : List CubeSeed :=
  [⟨2971, 100, 1485, 1054, 447, 766, 1485, 0x15e79a059752bb12d330922f86e1615681888ce01a8e6f4899c7e09c32e9cd2e43be54ab4dbb544f441f63e3a6d5d8372508439b1ac725e6a6184b0495a06010bdf24feef7283feb219a8f0330d07e2116454ff97f03dd150b55b0c131c0bc1433f394e47ad97aaad7c88dfe8e82e94ad069c5ef8999a2ab3cdaa8dc577b4e6b05b2992aa667b4ccc40a1a4f5eaf66d4649f3909ba57821d12f34bd5981f793be94ae1f9f89344b7c7241a1f56aa502016985975914548394b6f⟩,
   ⟨4159, 9, 2079, 539, 1288, 895, 2079, 0xaee0b3fcffd6474e10d3b229b838cebd42926a060858474f66d609b06ded87aaa512121d9c29f55598845e2816b54f7ef124c346aa8b21c0f7229c24b38f88e9ce06169376b0fe9e96fbfac2030a762d0a6e08bc86c6326b159d9eb3a8106fa784986724fe4eabe82653cbc91c768ca9d22854133b768137a2cdd48ee311f05b56b8a9b97b9c01a0743a22e681b813b7f75276ff7554e7ea0a4c32a9d2847ba9b73cd6d85e8fc431c73dccba2831bbd934c4177e2b594385b734be5ed87dfd2680bf79a54c67c4613281dfc422a12bd55ba617c93db9218c39acc3e3cb5970998e0072606aa06e25389295563a48e87739fdd75196262052e69035aed6c73e7a1a2e89f⟩,
   ⟨2161, 529, 1080, 1018, 565, 272, 1080, 0xe16ed0e04337b1063c8da830c3cba6279881120be617483ca368c2b8e2e8d8e584fafd2f05525c432624b2f0adb789cbb68096bb3ca4b5ff6db2cc8f6e60f90f122d3f488d9f7af645127c0249c4cc16b071268e993e72cdf187a6f0c834bd1b2c883d25e7ff9edc40dddd2b6e6cbba2825acf797d48752728f00e6d625e047df52e974a90354a⟩,
   ⟨757, 4, 378, 139, 124, 356, 378, 0x38b4f40834a4687f7b148fe07b4e5c925a0a915842e455cb0fb50f2055bef83c3a3bcb86ae4178b980c4bc0b919d25a⟩,
   ⟨8317, 36, 4158, 3789, 2628, 3610, 4158, 0x3a8e688c9d79815c733743db6e6d268754fe58d1ce9855d756e5a15b7bd334e1204ab8a216270a769fb25c82907d71f71774c0c7437501f095219dfa376ec0c97cddd3ba0864f4cc5af5fe8f23fd0a1d346249b9c2392278a193ad3f7e0bf2412544b576c61c956b02fa3fbcd035da811451fa925708e4085fa9bb7af6c66b21085135045160972803588bdf8c43463fc28463b5f4d4e8e89a79d154546e62255eba7cb461ef5bf2280720f21fede06d525c7691494b3a159f4dc5a15bacf4fd3faf8c81c5d0bd4a62352d24df5bf99d1e6f7ccf6038139c0b566d607724685f68b9ec9e5fb775a45b68ad19bdc87dfe4a6cd4df1480b85a9eb64d76e6469543ecf71e52998f84e75479dff6e55f7ecbfbd45edbd35c1ae7898d670a893e2860ada7a04ccc5369fc76324e7e1c4f08717ba0bcc8144a5fb41743817eba7e46fec0bcf663198f1581861f5364b1784e57daaf2dc90e186f020651ccd659407afb6df5c2d75ad816cb9108dae783858e50dc3f57637433b631f25a2aa53604b09b5f7cd6136ee9cc6c476ad446e7f4cdb45a3211a1d73cb02f85612bed65143a84ce79f010b44672d8c9c1084f9d90023452f228cce44375b64289ff85f88c7e12bdc9c38267995180509e1bf9add6e35f3bf412443680c871967d27246e19c7fe75d4d3edf7766d6b95287d8826c146d6c545332008609c6980507c79578292cf22d91036b463bc09⟩,
   ⟨109, 36, 54, 22, 40, 13, 54, 0x1e2eac4655efbc⟩,
   ⟨7561, 169, 3780, 458, 1570, 1, 3780, 0xc1624764ae333e64f0e466e4037d8fd81ccf5213fc74cc73e0a7383ec66c888b43a8aa86591c242eb49ea6e7fd5eeace1578d83704f449d1bf929a5e6f416e67b6ef1adea12a4afef0d2f66ddfb3f52ca84244e9d99304060bd3abf3dc92e14e01fc267d59389ce489576f2e9adfcbd60da4081bea156e77ed68525451200ffb7f5fbed0788e990d52353ec2d8a6119f58d2bad7648eeb8b2c23289a5d508f04d5314fd0f99290c7ff40fe0a3b00b5f4f811c072f9ea5f8af0ef155a37930aba13a6610a61463c3d6e9290ea08180adadfaf0d247c399b502c09f3c4c9ebd368394ae4c7dd71d9676a3499b8fda12ce8b35c1ba2b9cbda526cbe01068ef7c43376c235181dba78c03c13b8d137eb7ed5de753d2f754be4ab00be55ed9d1cc7f73d4d140d4c456947ca9e12f8e9c31911d74f1aceebdd5367e2413d87849f5f9918f4f2f8a5072803f9caf798750186a189ee91740ccf1323049c9e13772a909778aa51ac828e63b2cde2811f83fadc53e737dc0ccccb28e1a9001697e0fab7ba08d26a77e0a5be23b9b98be12e143bd83a632bf5f4f00a760154375a5d1a2eb2badaab8bfcfebd2abe41f90f28205920ceab0b51c468b8b35cf66f7c67d993522b47d13522dc9261c1071c1064eb48960e5f3ce79ee816efa⟩,
   ⟨379, 4, 189, 144, 155, 124, 189, 0xd8349b792225c07ef16b238f0f37d2f75f0304eed3d816c⟩,
   ⟨2377, 25, 1188, 1, 308, 511, 1188, 0x1aef7a7501a3a55ebf02822325bbdf4cdedc921bb948b258c3cfba7eafa6e44dfc97edbe0eacf0ea2ad2383c7e605b559a8a092a620704ecf2a74562fd49c3fe99f8addfe9da7697b3579563ded201e582827c94bab5eb92a7245fa3c1553ecf7f7881cd222adc07612b07bee595ba62bf994f655f4cb5c5a23beda051f876d7aa4ee7fee7be68ccae1c85103c9458e05c0d9d2f0⟩,
   ⟨541, 4, 270, 226, 258, 133, 270, 0x7876b4f0da6cf624d655e9daac6f6da547098f9ec3f8c92a8b343f53a25ee048e4f⟩,
   ⟨271, 36, 135, 35, 7, 30, 135, 0x7510102a5370a61db75ec8987ecd5abfa0⟩,
   ⟨433, 25, 216, 1, 149, 58, 216, 0xb999bf99394d7624ff652a9f6836400e7eddcd2e7b18e1575df959⟩,
   ⟨163, 4, 81, 15, 73, 51, 27, 0x5fffed7⟩,
   ⟨7129, 49, 3564, 2240, 1, 999, 1188, 0xbf9bbffbb7ffbcff7ffffffdadffff7f6dfff9dbbecffbbdfdbfffbfeffff3befefbbffffbf7fddffabfefdfefefdf7cffab73effffbfffffd73b5ffffffffdfbfffaffff79e74fffffff7bfffff9bdf75fffffdffffe7febffbffefdedddfffdfffffffff7fff7dfffd53f6fffdbfcfff97efcdffee77ffffbf7fe3ffddffbdff7dffeffffdff7febf5feffffffddffffdffedfe⟩]

private def cubeStage166320 : CubeStage := eval% makeCubeStage 55440 3 cubeSeeds166320

private def cubeWitnesses166320 : List CubeWitness :=
  eval% cubeSeeds166320.map (fun s => s.makeWitness 3)

private def cubePlan : List CubeStage :=
  [cubeStage5, cubeStage15, cubeStage105, cubeStage210, cubeStage420, cubeStage1260, cubeStage2520, cubeStage5040, cubeStage55440, cubeStage166320]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubeChecked5 : CheckedCubeRules 1 5 cubeStage5.tests cubeWitnesses5 := by
  repeat' refine CheckedCubeRules.cons ?_ ?_
  all_goals first | exact CheckedCubeRules.nil | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubeChecked15 : CheckedCubeRules 5 3 cubeStage15.tests cubeWitnesses15 := by
  repeat' refine CheckedCubeRules.cons ?_ ?_
  all_goals first | exact CheckedCubeRules.nil | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubeChecked105 : CheckedCubeRules 15 7 cubeStage105.tests cubeWitnesses105 := by
  repeat' refine CheckedCubeRules.cons ?_ ?_
  all_goals first | exact CheckedCubeRules.nil | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubeChecked210 : CheckedCubeRules 105 2 cubeStage210.tests cubeWitnesses210 := by
  repeat' refine CheckedCubeRules.cons ?_ ?_
  all_goals first | exact CheckedCubeRules.nil | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubeChecked420 : CheckedCubeRules 210 2 cubeStage420.tests cubeWitnesses420 := by
  repeat' refine CheckedCubeRules.cons ?_ ?_
  all_goals first | exact CheckedCubeRules.nil | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubeChecked1260 : CheckedCubeRules 420 3 cubeStage1260.tests cubeWitnesses1260 := by
  repeat' refine CheckedCubeRules.cons ?_ ?_
  all_goals first | exact CheckedCubeRules.nil | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubeChecked2520 : CheckedCubeRules 1260 2 cubeStage2520.tests cubeWitnesses2520 := by
  repeat' refine CheckedCubeRules.cons ?_ ?_
  all_goals first | exact CheckedCubeRules.nil | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubeChecked5040 : CheckedCubeRules 2520 2 cubeStage5040.tests cubeWitnesses5040 := by
  repeat' refine CheckedCubeRules.cons ?_ ?_
  all_goals first | exact CheckedCubeRules.nil | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubeChecked55440 : CheckedCubeRules 5040 11 cubeStage55440.tests cubeWitnesses55440 := by
  repeat' refine CheckedCubeRules.cons ?_ ?_
  all_goals first | exact CheckedCubeRules.nil | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubeChecked166320 : CheckedCubeRules 55440 3 cubeStage166320.tests cubeWitnesses166320 := by
  repeat' refine CheckedCubeRules.cons ?_ ?_
  all_goals first | exact CheckedCubeRules.nil | decide +kernel

private theorem cubePlan_checked : CheckedCubePlan 1 cubePlan := by
  refine CheckedCubePlan.cons (by decide) cubeChecked5 ?_
  refine CheckedCubePlan.cons (by decide) cubeChecked15 ?_
  refine CheckedCubePlan.cons (by decide) cubeChecked105 ?_
  refine CheckedCubePlan.cons (by decide) cubeChecked210 ?_
  refine CheckedCubePlan.cons (by decide) cubeChecked420 ?_
  refine CheckedCubePlan.cons (by decide) cubeChecked1260 ?_
  refine CheckedCubePlan.cons (by decide) cubeChecked2520 ?_
  refine CheckedCubePlan.cons (by decide) cubeChecked5040 ?_
  refine CheckedCubePlan.cons (by decide) cubeChecked55440 ?_
  refine CheckedCubePlan.cons (by decide) cubeChecked166320 ?_
  exact CheckedCubePlan.nil

/-- Para repartir o cálculo, b indica um dos 125 primeiros triplos e x é
o primeiro dígito da etapa seguinte. O bit yz percorre os outros dois.
Cada verificação cobre infinitos expoentes com esses restos. -/
private def prefixClosed (b x : ℕ) : Bool :=
  let i := b / 5 / 5
  let j := b / 5 % 5
  let k := b % 5
  let initial := commonMask 5 0 0 0 cubeStage5.tests (2 ^ 125 - 1)
  let next := commonMask 3 i j k cubeStage15.tests (2 ^ 27 - 1)
  !(initial.testBit b) || (List.range 9).all fun yz =>
    let c := x * 9 + yz
    !(next.testBit c) || closedCube 15 (i + 5 * (c / 3 / 3))
      (j + 5 * (c / 3 % 3)) (k + 5 * (c % 3)) (cubePlan.drop 2)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix0 (b x : ℕ) (hlo : 0 ≤ b) (hhi : b < 5) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix1 (b x : ℕ) (hlo : 5 ≤ b) (hhi : b < 10) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix2 (b x : ℕ) (hlo : 10 ≤ b) (hhi : b < 15) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix3 (b x : ℕ) (hlo : 15 ≤ b) (hhi : b < 20) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix4 (b x : ℕ) (hlo : 20 ≤ b) (hhi : b < 25) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix5 (b x : ℕ) (hlo : 25 ≤ b) (hhi : b < 30) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix6 (b x : ℕ) (hlo : 30 ≤ b) (hhi : b < 35) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix7 (b x : ℕ) (hlo : 35 ≤ b) (hhi : b < 40) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix8 (b x : ℕ) (hlo : 40 ≤ b) (hhi : b < 45) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix9 (b x : ℕ) (hlo : 45 ≤ b) (hhi : b < 50) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix10 (b x : ℕ) (hlo : 50 ≤ b) (hhi : b < 55) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix11 (b x : ℕ) (hlo : 55 ≤ b) (hhi : b < 60) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix12 (b x : ℕ) (hlo : 60 ≤ b) (hhi : b < 65) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix13 (b x : ℕ) (hlo : 65 ≤ b) (hhi : b < 70) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix14 (b x : ℕ) (hlo : 70 ≤ b) (hhi : b < 75) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix15 (b x : ℕ) (hlo : 75 ≤ b) (hhi : b < 80) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix16 (b x : ℕ) (hlo : 80 ≤ b) (hhi : b < 85) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix17 (b x : ℕ) (hlo : 85 ≤ b) (hhi : b < 90) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix18 (b x : ℕ) (hlo : 90 ≤ b) (hhi : b < 95) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix19 (b x : ℕ) (hlo : 95 ≤ b) (hhi : b < 100) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix20 (b x : ℕ) (hlo : 100 ≤ b) (hhi : b < 105) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix21 (b x : ℕ) (hlo : 105 ≤ b) (hhi : b < 110) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix22 (b x : ℕ) (hlo : 110 ≤ b) (hhi : b < 115) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix23 (b x : ℕ) (hlo : 115 ≤ b) (hhi : b < 120) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cubePrefix24 (b x : ℕ) (hlo : 120 ≤ b) (hhi : b < 125) (hx : x < 3) :
    prefixClosed b x = true := by
  interval_cases b <;> interval_cases x <;> decide +kernel

private theorem prefixClosed_all (b : Fin 125) (x : Fin 3) : prefixClosed b x = true := by
  have hg : (b : ℕ) / 5 < 25 := by omega
  generalize he : (b : ℕ) / 5 = g at hg
  interval_cases g
  · exact cubePrefix0 b x (by omega) (by omega) x.isLt
  · exact cubePrefix1 b x (by omega) (by omega) x.isLt
  · exact cubePrefix2 b x (by omega) (by omega) x.isLt
  · exact cubePrefix3 b x (by omega) (by omega) x.isLt
  · exact cubePrefix4 b x (by omega) (by omega) x.isLt
  · exact cubePrefix5 b x (by omega) (by omega) x.isLt
  · exact cubePrefix6 b x (by omega) (by omega) x.isLt
  · exact cubePrefix7 b x (by omega) (by omega) x.isLt
  · exact cubePrefix8 b x (by omega) (by omega) x.isLt
  · exact cubePrefix9 b x (by omega) (by omega) x.isLt
  · exact cubePrefix10 b x (by omega) (by omega) x.isLt
  · exact cubePrefix11 b x (by omega) (by omega) x.isLt
  · exact cubePrefix12 b x (by omega) (by omega) x.isLt
  · exact cubePrefix13 b x (by omega) (by omega) x.isLt
  · exact cubePrefix14 b x (by omega) (by omega) x.isLt
  · exact cubePrefix15 b x (by omega) (by omega) x.isLt
  · exact cubePrefix16 b x (by omega) (by omega) x.isLt
  · exact cubePrefix17 b x (by omega) (by omega) x.isLt
  · exact cubePrefix18 b x (by omega) (by omega) x.isLt
  · exact cubePrefix19 b x (by omega) (by omega) x.isLt
  · exact cubePrefix20 b x (by omega) (by omega) x.isLt
  · exact cubePrefix21 b x (by omega) (by omega) x.isLt
  · exact cubePrefix22 b x (by omega) (by omega) x.isLt
  · exact cubePrefix23 b x (by omega) (by omega) x.isLt
  · exact cubePrefix24 b x (by omega) (by omega) x.isLt

private theorem fullCubeClosed : closedCube 1 0 0 0 cubePlan = true := by
  change closedCube 1 0 0 0 (cubeStage5 :: cubeStage15 :: cubePlan.drop 2) = true
  apply closedCube_of_cells
  intro b hb first
  change b < 125 at hb
  change (commonMask 5 0 0 0 cubeStage5.tests (2 ^ 125 - 1)).testBit b = true at first
  simp only [Nat.one_mul, Nat.zero_add]
  change closedCube 5 (b / 5 / 5) (b / 5 % 5) (b % 5) (cubeStage15 :: cubePlan.drop 2) = true
  apply closedCube_of_cells
  intro c hc second
  change c < 27 at hc
  change (commonMask 3 (b / 5 / 5) (b / 5 % 5) (b % 5) cubeStage15.tests (2 ^ 27 - 1)).testBit c = true at second
  have all := prefixClosed_all ⟨b, hb⟩ ⟨c / 9, by omega⟩
  simp only [prefixClosed, first, Bool.not_true, Bool.false_or] at all
  have h := List.all_eq_true.mp all (c % 9) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change (!(commonMask 3 (b / 5 / 5) (b / 5 % 5) (b % 5) cubeStage15.tests (2 ^ 27 - 1)).testBit
    (c / 9 * 9 + c % 9) || _) = true at h
  simp only [Nat.div_add_mod', second, Bool.not_true, Bool.false_or] at h
  change closedCube 15 ((b / 5 / 5) + 5 * (c / 3 / 3))
    ((b / 5 % 5) + 5 * (c / 3 % 3)) ((b % 5) + 5 * (c % 3)) (cubePlan.drop 2) = true
  exact h

/-- A whole congruence class of multiplicities of 17, with the other three
exponents independent. -/
theorem no_square_seventeen_progression (i j k s a : ℕ) :
    numDerangements (3 * (17 ^ (1 + 166320 * s) * 5 ^ i * 7 ^ j * 13 ^ k) ^ 2 + 1) ≠ a ^ 2 := by
  have square_power (b e : ℕ) : (b ^ e) ^ 2 = (b ^ 2) ^ e := by
    rw [← pow_mul, Nat.mul_comm e 2, pow_mul]
  have hidx : 3 * (17 ^ (1 + 166320 * s) * 5 ^ i * 7 ^ j * 13 ^ k) ^ 2 + 1 =
      roundIndex i j k s := by
    simp only [roundIndex, mul_pow, square_power, pow_add, pow_one]
    ring
  rw [hidx]
  intro hs
  have hpos : 0 < 289 ^ (166320 * s) * (25 ^ i * 49 ^ j * 169 ^ k) := by positivity
  have hbig : 5 < roundIndex i j k s := by unfold roundIndex; omega
  have he : Even (roundIndex i j k s) := by
    unfold roundIndex
    exact (Odd.mul (by decide : Odd 867)
      ((Odd.pow (by decide : Odd 289)).mul
        (((Odd.pow (by decide : Odd 25)).mul (Odd.pow (by decide : Odd 49))).mul
          (Odd.pow (by decide : Odd 169))))).add_odd (by decide : Odd 1)
  have leftOpen := square_leaves_cube_open i j k s a hbig he hs cubePlan_checked (by decide)
  rw [Nat.mod_one, Nat.mod_one, Nat.mod_one] at leftOpen
  exact leftOpen fullCubeClosed

/-- The fixed 17 case that motivated this round. -/
theorem no_square_seventeen_times_five_seven_thirteen (i j k a : ℕ) :
    numDerangements (3 * (17 * 5 ^ i * 7 ^ j * 13 ^ k) ^ 2 + 1) ≠ a ^ 2 := by
  simpa only [Nat.mul_zero, Nat.add_zero, pow_one] using no_square_seventeen_progression i j k 0 a

end A000166.RoundSix
