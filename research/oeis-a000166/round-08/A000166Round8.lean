import A000166Round7

/-!
# A000166, round 8 — tests chosen from the parameter

The original target is R1.H2. This module gives necessary conditions for its
subfamily of indices 3u²+1. The cancellation argument is specialized from the cumulative proof (round 3).
The signed recurrence and its specification use the
same Mathlib identity as round 7. The factorial expansion here allows an
arbitrary positive modulus dividing n+s+1 and all nonnegative shifts s.
-/

namespace A000166.RoundEight

/-- Kurepa's left factorial L(k) = 0! + ... + (k-1)!, with L(0) = 0. -/
def leftFactorial : ℕ → ℕ
  | 0 => 0
  | k + 1 => leftFactorial k + k.factorial

/-- The modular recurrence for the signed derangement F(n) = (-1)^n D(n). -/
def signedResidue (q : ℕ) : ℕ → ZMod q
  | 0 => 1
  | k + 1 => 1 - ((k : ZMod q) + 1) * signedResidue q k

theorem signedResidue_spec (q n : ℕ) :
    signedResidue q n = (-1 : ZMod q)^n * (numDerangements n : ZMod q) := by
  induction n with
  | zero => simp [signedResidue]
  | succ n ih =>
    have h := congrArg (fun z : ℤ => (z : ZMod q)) (numDerangements_succ n)
    push_cast at h
    rw [signedResidue, ih, pow_succ, h]
    rcases neg_one_pow_eq_or (ZMod q) n with h | h <;> rw [h] <;> ring

private theorem leftFactorial_stable (q t : ℕ) (hq : 0 < q) (ht : q ≤ t) :
    (leftFactorial t : ZMod q) = (leftFactorial q : ZMod q) := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have hz := (ZMod.natCast_eq_zero_iff _ q).2 (Nat.dvd_factorial hq ht)
    simp [leftFactorial, hz, ih]

/-- An exact shifted factorial expansion in Z/q, also valid for composite q. -/
theorem shifted_identity (q n s : ℕ) (hq : 0 < q) (hd : q ∣ n + s + 1) :
    (leftFactorial s : ZMod q) + (s.factorial : ZMod q) * signedResidue q n =
      (leftFactorial q : ZMod q) := by
  induction n generalizing s with
  | zero =>
    have hle : q ≤ s + 1 := Nat.le_of_dvd (by omega) (by simpa using hd)
    simpa [signedResidue, leftFactorial] using leftFactorial_stable q (s+1) hq hle
  | succ n ih =>
    have hd' : q ∣ n + (s+1) + 1 := by rwa [show n + (s+1) + 1 = n.succ + s + 1 by omega]
    have hh := ih (s+1) hd'
    have hz := (ZMod.natCast_eq_zero_iff _ q).2 hd
    push_cast at hz
    have hsum : (s : ZMod q) + 1 = -((n : ZMod q) + 1) := by linear_combination hz
    rw [← hh, leftFactorial, Nat.factorial_succ, signedResidue]
    push_cast
    rw [hsum]
    ring

/-- The value tested for a divisor of n+s+1. -/
def shiftedTest (q s : ℕ) : ZMod q :=
  (s.factorial : ZMod q) * ((leftFactorial q : ZMod q) - leftFactorial s)

private theorem shifted_of_square_residue (q n s : ℕ) (hq : 0 < q)
    (hd : q ∣ n + s + 1) (hs : IsSquare (signedResidue q n)) :
    IsSquare (shiftedTest q s) := by
  obtain ⟨a, ha⟩ := hs.exists_sq
  have h := shifted_identity q n s hq hd
  rw [ha] at h
  apply (isSquare_iff_exists_sq _).2
  refine ⟨(s.factorial : ZMod q) * a, ?_⟩
  unfold shiftedTest
  rw [← h]
  ring

theorem shifted_square_test (q n s a : ℕ) (hq : 0 < q) (he : Even n)
    (hd : q ∣ n + s + 1) (hs : numDerangements n = a^2) :
    IsSquare (shiftedTest q s) := by
  apply shifted_of_square_residue q n s hq hd
  rw [signedResidue_spec, he.neg_one_pow, one_mul, hs, Nat.cast_pow]
  exact (isSquare_iff_exists_sq _).2 ⟨_, rfl⟩

/-- Removing the square factor u² gives genuine information even at primes dividing u. -/
theorem cofactor_square_test (u a q : ℕ) (hu : 0 < u) (ho : Odd u)
    (hq : 0 < q) (hd : q ∣ 3*u^2) (hs : numDerangements (3*u^2+1) = a^2) :
    IsSquare (3 * ((leftFactorial q : ZMod q) - 1)) := by
  let j := 3*u^2 - 1
  have hpos : 0 < 3*u^2 := by positivity
  have hj : j + 1 = 3*u^2 := by dsimp [j]; omega
  have hod : Odd (3*u^2) := (by decide : Odd 3).mul (ho.pow : Odd (u^2))
  have hjEven : Even j := by
    have hmod := Nat.odd_iff.mp hod
    exact Nat.even_iff.mpr (by omega)
  let c := numDerangements j + numDerangements (j+1)
  have hfac : 3*u^2*c = a^2 := by
    have hn : j+2 = 3*u^2+1 := by omega
    rw [← hs, ← hn, numDerangements_add_two, hj]
    simp only [c, hj]
  have hdiv : u ∣ a := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).1
    (show u^2 ∣ a^2 from ⟨3*c, by rw [← hfac]; ring⟩)
  obtain ⟨b, hb⟩ := hdiv
  have hsq : 3*c = b^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.ne_of_gt hu)) (a := u^2)
    calc u^2*(3*c) = 3*u^2*c := by ring
         _ = a^2 := hfac
         _ = u^2*b^2 := by rw [hb]; ring
  have hd' : q ∣ j + 1 := hj ▸ hd
  have first := shifted_identity q j 0 hq (by simpa using hd')
  have h0 : (numDerangements j : ZMod q) = leftFactorial q := by
    simpa [leftFactorial, signedResidue_spec, hjEven.neg_one_pow] using first
  have hzero := (ZMod.natCast_eq_zero_iff _ q).2 hd'
  have h1 : (numDerangements (j+1) : ZMod q) = -1 := by
    have h := signedResidue_spec q (j+1)
    rw [signedResidue, ← Nat.cast_succ, hzero, zero_mul, sub_zero,
      hj, hod.neg_one_pow, neg_one_mul] at h
    rw [hj]
    linear_combination h
  have hc : (c : ZMod q) = (leftFactorial q : ZMod q) - 1 := by
    dsimp [c]
    push_cast
    rw [h0, h1]
    ring
  apply (isSquare_iff_exists_sq _).2
  refine ⟨(b : ZMod q), ?_⟩
  have cast := congrArg (fun t : ℕ => (t : ZMod q)) hsq
  push_cast at cast
  rwa [hc] at cast

/-- Both divisor tests at the modulus q. -/
def passesAt (u q : ℕ) : Prop :=
  (q ∣ 3*u^2 → IsSquare (3 * ((leftFactorial q : ZMod q) - 1))) ∧
  ∀ s : ℕ, q ∣ (3*u^2+1) + s + 1 → IsSquare (shiftedTest q s)

theorem square_forces_adaptive_tests (u a : ℕ) (hu : 1 < u)
    (hs : numDerangements (3*u^2+1) = a^2) (q : ℕ) (hq : 0 < q) : passesAt u q := by
  have ho := (A000166.RoundSeven.square_forces_offsets hu hs).1
  have he : Even (3*u^2+1) := ((by decide : Odd 3).mul (ho.pow : Odd (u^2))).add_one
  exact ⟨fun hd => cofactor_square_test u a q (by omega) ho hq hd hs,
    fun s hd => shifted_square_test q _ s a hq he hd hs⟩


/-- At one prime, testing every shift is equivalent to testing that single
signed derangement residue. The unique useful shift modulo p has s < p. -/
theorem all_shifts_iff (p n : ℕ) (hp : p.Prime) :
    (∀ s : ℕ, p ∣ n+s+1 → IsSquare (shiftedTest p s)) ↔ IsSquare (signedResidue p n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, fun h s hs => shifted_of_square_residue p n s hp.pos hs h⟩
  intro hall
  let s := p - 1 - n % p
  have hr := Nat.mod_lt n hp.pos
  have hsum : n % p + s + 1 = p := by dsimp [s]; omega
  have hsmall : s < p := by omega
  have hd : p ∣ n+s+1 := by
    refine ⟨n / p + 1, ?_⟩
    have h := Nat.div_add_mod n p
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfact (k : ℕ) (hk : k < p) : ¬p ∣ k.factorial := by
    induction k with
    | zero => simpa using hp.not_dvd_one
    | succ k ih =>
      rw [Nat.factorial_succ]
      rintro h
      rcases hp.dvd_mul.mp h with h | h
      · exact (by omega : ¬ p ≤ k+1) (Nat.le_of_dvd (by omega) h)
      · exact ih (by omega) h
  have hunit : (s.factorial : ZMod p) ≠ 0 :=
    fun h => hfact s hsmall ((ZMod.natCast_eq_zero_iff _ _).1 h)
  obtain ⟨v, hv⟩ := (hall s hd).exists_sq
  have h := shifted_identity p n s hp.pos hd
  unfold shiftedTest at hv
  rw [← h] at hv
  apply (isSquare_iff_exists_sq _).2
  refine ⟨v / (s.factorial : ZMod p), ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hunit)]
  linear_combination hv

/-- Specific, unrestricted divisibility exclusions for the parameter. -/
theorem no_square_of_listed_prime (u a p : ℕ) (hu : 1 < u) (hd : p ∣ u)
    (hp : p = 223 ∨ p = 227 ∨ p = 241 ∨ p = 251) :
    numDerangements (3*u^2+1) ≠ a^2 := by
  intro hs
  have hq : 0 < p := by rcases hp with h | h | h | h <;> omega
  have hdiv : p ∣ 3*u^2 := hd.trans ⟨3*u, by ring⟩
  obtain ⟨v, hv⟩ := ((square_forces_adaptive_tests u a hu hs p hq).1 hdiv).exists_sq
  have bad : ∀ x : ZMod p, 3 * ((leftFactorial p : ZMod p) - 1) ≠ x^2 := by
    rcases hp with rfl | rfl | rfl | rfl <;> decide +kernel
  exact bad v hv



/-- Modular evaluation keeps both the factorial term and its partial sum small. -/
private def leftLoop (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, total => total
  | fuel+1, k, term, total =>
    leftLoop q fuel (k+1) ((term*(k+1))%q) ((total+term)%q)

private theorem leftLoop_sound (q fuel k term total : ℕ)
    (ht : (term : ZMod q) = k.factorial) (ha : (total : ZMod q) = leftFactorial k) :
    (leftLoop q fuel k term total : ZMod q) = leftFactorial (k+fuel) := by
  induction fuel generalizing k term total with
  | zero => simpa [leftLoop] using ha
  | succ fuel ih =>
    rw [leftLoop, show k+(fuel+1) = k+1+fuel by omega]
    apply ih
    · simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, ht]
      ring
    · simp [ZMod.natCast_mod, ht, ha, leftFactorial]

set_option maxRecDepth 20000 in
private theorem factor3697_value :
    3 * ((leftFactorial 3697 : ZMod 3697) - 1) = 2233 := by
  have calcSum : leftLoop 3697 3697 0 1 0 = 3210 := by decide +kernel
  have h := leftLoop_sound 3697 3697 0 1 0 (by decide) (by decide)
  rw [calcSum] at h
  change (3210 : ZMod 3697) = leftFactorial 3697 at h
  rw [← h]
  decide

/-- The final parameter in the finite experiment has the factor 3697.
This obstruction certifies every multiple of 3697, however large. -/
theorem no_square_of_factor_3697 (u a : ℕ) (hu : 1 < u) (hd : 3697 ∣ u) :
    numDerangements (3*u^2+1) ≠ a^2 := by
  intro hs
  have hdiv : 3697 ∣ 3*u^2 := hd.trans ⟨3*u, by ring⟩
  have h := (square_forces_adaptive_tests u a hu hs 3697 (by decide)).1 hdiv
  rw [factor3697_value] at h
  have hJ : jacobiSym (2233 : ℤ) 3697 = -1 := by decide +kernel
  exact (ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ) h

/-- The two offset conditions and the two ordinary local tests compared in round 7. -/
def roundSevenLocal (u : ℕ) : Prop :=
  IsSquare ((u : ZMod 103)^2-2) ∧ IsSquare ((u : ZMod 16481)^2-3) ∧
  IsSquare (signedResidue 10609 ((3*u^2+1)%10609)) ∧
  IsSquare (signedResidue 16481 ((3*u^2+1)%16481))

private theorem index_mod {u v q : ℕ} (hu : u ≡ v [MOD q]) :
    (3*u^2+1) ≡ (3*v^2+1) [MOD q] :=
  ((hu.pow 2).mul_left 3).add_right 1

-- Reuse the cumulative A000166 proof of the negative Jacobi sign.
private theorem negative_jacobi_before_multiple (A m : ℕ) (hA : 0 < A)
    (hm : m % (4 * A) = 4 * A - 1) : jacobiSym (-(A : ℤ)) m = -1 := by
  let r := 4 * A - 1
  have hr4 : r % 4 = 3 := by dsimp [r]; omega
  have hrpos : 0 < r := by dsimp [r]; omega
  have hodd : Odd r := Nat.odd_iff.mpr (by omega)
  have hm4 : m % 4 = 3 := by
    rw [← Nat.mod_mod_of_dvd m (dvd_mul_right 4 A), hm]
    exact hr4
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right _ hmodd, Int.natAbs_neg, Int.natAbs_natCast, hm]
  change jacobiSym (-(A : ℤ)) r = -1
  have he : 4 * (-(A : ℤ)) = -1 - (r : ℤ) := by
    dsimp [r]
    omega
  calc
    jacobiSym (-(A : ℤ)) r = jacobiSym (4 * (-(A : ℤ))) r := by
      rw [jacobiSym.mul_left, jacobiSym.at_four hodd, one_mul]
    _ = jacobiSym (-1) r := by
      apply jacobiSym.mod_left'
      rw [he, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]
    _ = -1 := by
      rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_mod_four, hr4]
      decide


/-- A divisor of u−t or u+t gives u² ≡ t². For an odd seed index r=3t²+1,
the local test at q>r uses the fixed negative integer -D(r). -/
theorem parameter_shift_witness {u t q : ℕ} (he : Odd (3*t^2+1)) (hq : 3*t^2+1 < q)
    (hmod : u^2 ≡ t^2 [MOD q]) (hj : jacobiSym (-(numDerangements (3*t^2+1) : ℤ)) q = -1) :
    ¬IsSquare (signedResidue q ((3*u^2+1)%q)) := by
  have hr : (3*u^2+1)%q = 3*t^2+1 := calc
    _ = (3*t^2+1)%q := (hmod.mul_left 3).add_right 1
    _ = _ := Nat.mod_eq_of_lt hq
  rw [hr, signedResidue_spec, he.neg_one_pow, neg_one_mul]
  simpa only [Int.cast_neg, Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hj

/-- Detect a failure with a divisor of u−2, using only -D(13). -/
theorem minus_two_witness {u q : ℕ} (hu : 2 ≤ u) (hq : 13 < q)
    (hd : q ∣ u-2) (hj : jacobiSym (-(numDerangements 13 : ℤ)) q = -1) :
    ¬IsSquare (signedResidue q ((3*u^2+1)%q)) := by
  have he : u ≡ 2 [MOD q] := (Nat.modEq_sub hu).of_dvd hd
  exact parameter_shift_witness (t := 2) (by decide) hq (he.pow 2) hj

/-- Direct composite-modulus test on an arbitrary parameter above 15. -/
theorem no_square_from_minus_two_symbol {u : ℕ} (hu : 15 < u)
    (hJ : jacobiSym (-(numDerangements 13 : ℤ)) (u-2) = -1) :
    ∀ a : ℕ, numDerangements (3*u^2+1) ≠ a^2 := by
  intro a hs
  have ho := (A000166.RoundSeven.square_forces_offsets (by omega) hs).1
  have he : Even (3*u^2+1) := ((by decide : Odd 3).mul (ho.pow : Odd (u^2))).add_one
  have h := A000166.RoundSeven.ordinary_square_residue (u-2) _ a he hs
  apply minus_two_witness (u := u) (by omega) (by omega) (dvd_refl _) hJ
  rwa [signedResidue_spec]

/-- On this whole progression the modulus q = u−2 always certifies the exclusion. -/
theorem minus_two_progression (u : ℕ) (hu : 2 < u) (hres : u % 9163171728 = 1) :
    jacobiSym (-(numDerangements 13 : ℤ)) (u-2) = -1 ∧
      ∀ a : ℕ, numDerangements (3*u^2+1) ≠ a^2 := by
  have hD : numDerangements 13 = 2290792932 := by decide +kernel
  have hJ : jacobiSym (-(numDerangements 13 : ℤ)) (u-2) = -1 := by
    apply negative_jacobi_before_multiple
    · rw [hD]; decide
    · rw [hD]
      change (u-2)%9163171728 = 9163171727
      omega
  exact ⟨hJ, no_square_from_minus_two_symbol (by omega) hJ⟩

private theorem prime_witness_of_jacobi (A : ℤ) (m : ℕ) :
    jacobiSym A m = -1 → ∃ p, p.Prime ∧ p ∣ m ∧ jacobiSym A p = -1 := by
  induction m using Nat.prime_composite_induction with
  | zero => simp
  | one => simp
  | prime p hp => exact fun h => ⟨p, hp, dvd_refl _, h⟩
  | composite a ha ia b hb ib =>
    rw [jacobiSym.mul_right' A (by omega : a ≠ 0) (by omega : b ≠ 0)]
    intro h
    have hor : jacobiSym A a = -1 ∨ jacobiSym A b = -1 := by
      rcases jacobiSym.trichotomy A a with e | e | e
      · rw [e, zero_mul] at h; omega
      · exact Or.inr (by simpa [e] using h)
      · exact Or.inl e
    rcases hor with h | h
    · obtain ⟨p,hp,hd,hJ⟩ := ia h
      exact ⟨p,hp,hd.trans (dvd_mul_right a b),hJ⟩
    · obtain ⟨p,hp,hd,hJ⟩ := ib h
      exact ⟨p,hp,hd.trans (dvd_mul_left b a),hJ⟩

private theorem local_seeds {u : ℕ} (h5 : u ≡ 5 [MOD 10609]) (h1 : u ≡ 1 [MOD 16481]) :
    roundSevenLocal u := by
  have hu103 : (u : ZMod 103) = 5 :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (h5.of_dvd (by decide : 103 ∣ 10609))
  have hu16481 : (u : ZMod 16481) = 1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
  refine ⟨⟨34, ?_⟩, ⟨6968, ?_⟩, ⟨1617, ?_⟩, ⟨3, ?_⟩⟩
  · rw [hu103]; decide +kernel
  · rw [hu16481]; decide +kernel
  · rw [show (3*u^2+1)%10609 = 76 from index_mod h5]; decide +kernel
  · rw [show (3*u^2+1)%16481 = 4 from index_mod h1]; decide +kernel

/-- Every divisor of u²−1 is blind to both adaptive tests, even if it is large. -/
theorem passes_when_square_one {u q : ℕ} (hq : 0 < q) (hu : u^2 ≡ 1 [MOD q]) :
    passesAt u q := by
  constructor
  · intro hd
    have h3 : q ∣ 3 := ((hu.mul_left 3).dvd_iff (dvd_refl q)).1 hd
    have hz := (ZMod.natCast_eq_zero_iff 3 q).2 h3
    rw [show (3 : ZMod q) = 0 from hz, zero_mul]
    exact ⟨0, by simp⟩
  · intro s hd
    have h4 : q ∣ 4+s+1 := ((((hu.mul_left 3).add_right 1).add_right s |>.add_right 1).dvd_iff (dvd_refl q)).1 hd
    exact shifted_square_test q 4 s 3 hq (by decide) h4 (by decide)

private theorem passes_five {u q : ℕ} (hq : q = 11 ∨ q = 103)
    (hu : u ≡ 5 [MOD q]) : passesAt u q := by
  constructor
  · intro hd
    have hd75 : q ∣ 75 := (((hu.pow 2).mul_left 3).dvd_iff (dvd_refl q)).1 hd
    rcases hq with rfl | rfl
    · exact ((by decide : ¬11 ∣ 75) hd75).elim
    · exact ((by decide : ¬103 ∣ 75) hd75).elim
  · intro s hd
    have h76 : q ∣ 76+s+1 := (((index_mod hu).add_right s |>.add_right 1).dvd_iff (dvd_refl q)).1 hd
    apply shifted_of_square_residue q 76 s (by rcases hq with rfl | rfl <;> decide) h76
    rcases hq with rfl | rfl
    · exact ⟨1, by decide +kernel⟩
    · exact ⟨31, by decide +kernel⟩

private theorem coprime_modulus (K C B : ℕ) (hc : 0 < C) (hK : K.Coprime C) :
    ∃ M : ℕ, 0 < M ∧ K.Coprime M ∧ C ∣ M ∧
      ∀ q : ℕ, 0 < q → q ≤ B → K.Coprime q → q ∣ M := by
  induction B with
  | zero => exact ⟨C, hc, hK, dvd_refl _, by intros; omega⟩
  | succ B ih =>
    obtain ⟨M, hm, hcop, hbase, hsmall⟩ := ih
    by_cases hb : K.Coprime (B+1)
    · have hd : M ∣ M*(B+1) := dvd_mul_right _ _
      refine ⟨M*(B+1), Nat.mul_pos hm (by omega), hcop.mul_right hb, hbase.trans hd, ?_⟩
      intro q hq hmax hqK
      by_cases e : q = B+1
      · exact e ▸ dvd_mul_left (B+1) M
      · exact (hsmall q hq (by omega) hqK).trans hd
    · refine ⟨M, hm, hcop, hbase, ?_⟩
      intro q hq hmax hqK
      by_cases e : q = B+1
      · exact (hb (e ▸ hqK)).elim
      · exact hsmall q hq (by omega) hqK

/-- No bounded list of primes will cover this branch by the normalized cofactor
and any of the translated tests. The examples pass all four round-7 local
tests and the offset-five square test at 11, and have no prime factor ≤ B. -/
theorem no_finite_prime_cutoff (B T : ℕ) :
    ∃ u : ℕ, T < u ∧ 1 < u ∧ Odd u ∧ ¬3 ∣ u ∧ roundSevenLocal u ∧
      IsSquare (3*(u : ZMod 11)^2-4) ∧ u % 9163171728 = 1 ∧
      ∀ p : ℕ, p.Prime → p ≤ B → ¬p ∣ u ∧ ¬p ∣ u-2 ∧ passesAt u p := by
  -- K = 11·103², C = 6·16481·(4D(13)). Use u = 5 at K, u = 1 at M.
  obtain ⟨M, hM, hco, hbase, hdiv⟩ := coprime_modulus 116699 (98886*9163171728) B (by decide) (by decide)
  have hb : 98886 ∣ M := (dvd_mul_right _ _).trans hbase
  have hperiod : 9163171728 ∣ M := (dvd_mul_left _ _).trans hbase
  let k := Nat.chineseRemainder hco 5 1
  let step := 116699*M*(T+2)
  let u := k.val+step
  have hlarge := Nat.le_mul_of_pos_left (T+2) (Nat.mul_pos (by decide : 0 < 116699) hM)
  have huT : T < u := by dsimp [u, step]; omega
  have hu2 : 1 < u := by dsimp [u, step]; omega
  have hd1 : 116699 ∣ step := ⟨M*(T+2), by dsimp [step]; ring⟩
  have hd2 : M ∣ step := ⟨116699*(T+2), by dsimp [step]; ring⟩
  have h5 : u ≡ 5 [MOD 116699] := (Nat.add_modEq_left_iff.2 hd1).trans k.property.1
  have h1 : u ≡ 1 [MOD M] := (Nat.add_modEq_left_iff.2 hd2).trans k.property.2
  have hu11 := h5.of_dvd (by decide : 11 ∣ 116699)
  have hx11 : (u : ZMod 11) = 5 := (ZMod.natCast_eq_natCast_iff _ _ _).2 hu11
  have hu2mod := h1.of_dvd ((by decide : 2 ∣ 98886).trans hb)
  have hu3mod := h1.of_dvd ((by decide : 3 ∣ 98886).trans hb)
  refine ⟨u, huT, hu2, Nat.odd_iff.mpr hu2mod, fun hd => (by decide : ¬3 ∣ 1)
    ((hu3mod.dvd_iff (dvd_refl 3)).1 hd), local_seeds (h5.of_dvd (by decide))
    (h1.of_dvd ((by decide : 16481 ∣ 98886).trans hb)), ⟨4, by rw [hx11]; decide⟩, h1.of_dvd hperiod, ?_⟩
  intro p hp hpB
  by_cases ep : p = 11 ∨ p = 103
  · have hd : p ∣ 116699 := by rcases ep with rfl | rfl <;> decide
    have hp5 : ¬p ∣ 5 := by rcases ep with rfl | rfl <;> decide
    have hu := h5.of_dvd hd
    have hnot : ¬ 5 ≡ 2 [MOD p] := by rcases ep with rfl | rfl <;> decide
    exact ⟨fun h => hp5 ((hu.dvd_iff (dvd_refl _)).1 h),
      fun h => hnot (hu.symm.trans ((Nat.modEq_sub hu2).of_dvd h)), passes_five ep hu⟩
  · have hn11 : ¬p ∣ 11 := fun h => ep (.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).1 h))
    have hn103 : ¬p ∣ 103 := fun h => ep (.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).1 h))
    have hcp : Nat.Coprime 116699 p := (hp.coprime_iff_not_dvd.2 (by
      change ¬p ∣ 11*103*103
      rw [hp.dvd_mul, hp.dvd_mul]
      tauto)).symm
    have hu := h1.of_dvd (hdiv p hp.pos hpB hcp)
    exact ⟨fun h => hp.not_dvd_one ((hu.dvd_iff (dvd_refl _)).1 h),
      fun h => hp.not_dvd_one (hu.symm.trans ((Nat.modEq_sub hu2).of_dvd h)).dvd',
      passes_when_square_one hp.pos (by simpa using hu.pow 2)⟩

/-- An explicit variable modulus wins on examples escaping every prescribed
prime bound. A prime factor of u−2 above that bound gives a nonsquare. -/
theorem large_prime_from_parameter (B T : ℕ) :
    ∃ u p : ℕ, T < u ∧ u % 9163171728 = 1 ∧ roundSevenLocal u ∧
      IsSquare (3*(u : ZMod 11)^2-4) ∧
      (∀ q : ℕ, q.Prime → q ≤ B → passesAt u q) ∧
      p.Prime ∧ B < p ∧ p ∣ u-2 ∧ jacobiSym (-(numDerangements 13 : ℤ)) p = -1 ∧
      ¬IsSquare (signedResidue p ((3*u^2+1)%p)) ∧
      ∀ a : ℕ, numDerangements (3*u^2+1) ≠ a^2 := by
  obtain ⟨u,huT,hu,-,-,hs,hs11,hres,hpass⟩ := no_finite_prime_cutoff (max B 13) (max T 2)
  have hu2 : 2 < u := lt_of_le_of_lt (le_max_right _ _) huT
  obtain ⟨hJ,hn⟩ := minus_two_progression u hu2 hres
  obtain ⟨p,hp,hdu,hJp⟩ := prime_witness_of_jacobi _ _ hJ
  have hbig : max B 13 < p := by
    by_contra! hh
    exact (hpass p hp hh).2.1 hdu
  exact ⟨u,p,lt_of_le_of_lt (le_max_left _ _) huT,hres,hs,hs11,
    fun q hq hh => (hpass q hq (hh.trans (le_max_left _ _))).2.2,
    hp,lt_of_le_of_lt (le_max_left _ _) hbig,hdu,hJp,
    minus_two_witness (by omega) (lt_of_le_of_lt (le_max_right _ _) hbig) hdu hJp,hn⟩

end A000166.RoundEight
