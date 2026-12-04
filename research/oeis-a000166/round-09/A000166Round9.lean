import A000166Round8

/-!
# A000166, round 9 — offset failures and primes dividing exactly once

The target is the square case R1.H2. The parameter results below apply to the
branch n = 3u²+1. The block interpolation and valuation test apply to all n.
-/
namespace A000166.RoundNine

open A000166.RoundEight (signedResidue signedResidue_spec)

/-- A first-order prime test at each of the four neighbours of u. -/
def passesTwoAndFour (u : ℕ) : Prop :=
  ∀ t ∈ [2, 4], ∀ p : ℕ, p.Prime → (p ∣ u-t ∨ p ∣ u+t) →
    IsSquare (signedResidue p ((3*u^2+1) % p))

/-- The conditions on n in the project's statement of R1.H2. -/
def h2Index (n : ℕ) : Prop :=
  10000 < n ∧ Even n ∧ (n % 8 = 4 ∨ n % 8 = 6) ∧
  (∀ p : ℕ, p ≤ 71 → p.Prime → p ∣ numDerangements (n % p) →
    p^2 ∣ numDerangements (n % (p^2))) ∧
  (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
    p ∣ n-1 → p^2 ∣ n-1)

private theorem signed_zero_iff (q n : ℕ) :
    signedResidue q n = 0 ↔ q ∣ numDerangements n := by
  rw [signedResidue_spec, ← ZMod.natCast_eq_zero_iff]
  rcases neg_one_pow_eq_or (ZMod q) n with h | h <;> simp [h]

/-- A counterexample to the exhaustiveness of the two offsets inside H2's hypotheses. -/
theorem offsets_miss_241 : h2Index (3*241^2+1) ∧ passesTwoAndFour 241 := by
  constructor
  · change h2Index 174244
    refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro p hb hp hd
      have tab : ∀ i : Fin 72, i.val.Prime →
          signedResidue i.val (174244 % i.val) = 0 → i.val = 3 := by decide +kernel
      have h3 := tab ⟨p, by omega⟩ hp ((signed_zero_iff p _).2 hd)
      change p = 3 at h3
      subst p
      decide +kernel
    · intro p hp
      rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> decide
  · intro t ht p hp hd
    have hh : p ∣ 239 ∨ p ∣ 243 ∨ p ∣ 237 ∨ p ∣ 245 := by
      simp at ht
      rcases ht with rfl | rfl
      · change p ∣ 239 ∨ p ∣ 243 at hd
        exact hd.elim Or.inl (fun h => Or.inr (Or.inl h))
      · change p ∣ 237 ∨ p ∣ 245 at hd
        exact Or.inr (Or.inr hd)
    have hbound : p < 246 := by
      rcases hh with h|h|h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    have primes : ∀ i : Fin 246, i.val.Prime →
        (i.val ∣ 239 ∨ i.val ∣ 243 ∨ i.val ∣ 237 ∨ i.val ∣ 245) →
        i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 79 ∨ i.val = 239 := by decide +kernel
    rcases primes ⟨p, hbound⟩ hp hh with h|h|h|h|h <;> change p = _ at h <;> subst p
    · exact ⟨0, by decide +kernel⟩
    · exact ⟨2, by decide +kernel⟩
    · exact ⟨1, by decide +kernel⟩
    · exact ⟨30, by decide +kernel⟩
    · exact ⟨115, by decide +kernel⟩

-- The coefficient of a displacement divisible by p. Its square vanishes modulo p².
private def slope (p : ℕ) : ℕ → ZMod (p^2)
  | 0 => -signedResidue (p^2) (p-1)
  | j+1 => -signedResidue (p^2) j - ((j : ZMod (p^2))+1) * slope p j

private theorem block_formula (p : ℕ) (hp : 0 < p) (k j : ℕ) :
    signedResidue (p^2) (k*p+j) = signedResidue (p^2) j +
      (k : ZMod (p^2)) * (p : ZMod (p^2)) * slope p j := by
  have nil : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have jump : (k+1)*p = k*p+(p-1)+1 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hj : ((k*p+(p-1) : ℕ) : ZMod (p^2))+1 = ((k : ZMod (p^2))+1)*(p : ZMod (p^2)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
        congrArg (fun z : ℕ => (z : ZMod (p^2))) jump.symm
    have base : signedResidue (p^2) ((k+1)*p) =
        1 + ((k : ZMod (p^2))+1)*(p : ZMod (p^2))*slope p 0 := by
      conv_lhs => rw [jump, signedResidue, ih (p-1), hj]
      rw [slope]
      linear_combination -((k : ZMod (p^2))+1)*(k : ZMod (p^2))*slope p (p-1)*nil
    induction j with
    | zero => simpa [signedResidue] using base
    | succ j hjr =>
      rw [Nat.add_succ, signedResidue, hjr, slope, signedResidue]
      push_cast
      linear_combination -((k : ZMod (p^2))+1)^2 * slope p j * nil

/-- Two consecutive p-blocks determine every signed residue modulo p². -/
theorem block_interpolation (p : ℕ) (hp : 0 < p) (k r : ℕ) :
    signedResidue (p^2) (k*p+r) = signedResidue (p^2) r +
      (k : ZMod (p^2)) * (signedResidue (p^2) (p+r) - signedResidue (p^2) r) := by
  have first := block_formula p hp 1 r
  simp only [one_mul, Nat.cast_one] at first
  rw [block_formula p hp k r, first]
  ring

private theorem lift_divisibility {p n c : ℕ} (hp : 0 < p)
    (h : signedResidue (p^2) n = ((p*c : ℕ) : ZMod (p^2))) :
    p ∣ numDerangements n ∧ (p^2 ∣ numDerangements n ↔ p ∣ c) := by
  have hpq : p ∣ p^2 := dvd_pow_self p (by decide)
  have low := congrArg (ZMod.castHom hpq (ZMod p)) h
  simp only [signedResidue_spec, map_mul, map_pow, map_neg, map_one, map_natCast] at low
  have lo : signedResidue p n = ((p*c : ℕ) : ZMod p) := by simpa only [signedResidue_spec] using low
  refine ⟨(signed_zero_iff p n).1 (lo.trans ((ZMod.natCast_eq_zero_iff _ p).2 (dvd_mul_right p c))), ?_⟩
  rw [← signed_zero_iff, h, ZMod.natCast_eq_zero_iff, pow_two, Nat.mul_dvd_mul_iff_left hp]

/-- A root at r modulo p lifts precisely when A+B*(n/p) vanishes modulo p. -/
theorem prime_square_lift {p n r A B : ℕ} (hp : 0 < p) (hr : n % p = r)
    (ha : signedResidue (p^2) r = ((p*A : ℕ) : ZMod (p^2)))
    (hb : signedResidue (p^2) (p+r) = ((p*(A+B) : ℕ) : ZMod (p^2))) :
    p ∣ numDerangements n ∧ (p^2 ∣ numDerangements n ↔ p ∣ A+B*(n/p)) := by
  apply lift_divisibility hp
  have at_n : n / p * p + r = n := by rw [Nat.mul_comm (n / p) p, ← hr, Nat.div_add_mod]
  calc
    _ = signedResidue (p^2) (n/p*p+r) := congrArg _ at_n.symm
    _ = _ := block_interpolation p hp (n/p) r
    _ = _ := by rw [ha, hb]; push_cast; ring

/-- Valuation one at any prime excludes a square, independently of parity. -/
theorem not_square_of_exact_prime {p n : ℕ} (hp : p.Prime)
    (low : p ∣ numDerangements n) (high : ¬ p^2 ∣ numDerangements n) :
    ∀ a : ℕ, numDerangements n ≠ a^2 := by
  intro a hs
  rw [hs] at low high
  exact high (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow low) 2)

private theorem only_lift {p A B k z : ℕ} (hp : 0 < p)
    (table : ∀ i : Fin p, p ∣ A+B*i.val ↔ i.val=z) :
    p ∣ A+B*k ↔ k % p = z := by
  have eq := ((Nat.mod_modEq k p).mul_left B).add_left A
  exact (eq.dvd_iff (dvd_refl p)).symm.trans (table ⟨_, Nat.mod_lt k hp⟩)

/-- When n ≡ 28 mod 83, exactly one of the 83 lifts preserves divisibility by 83². -/
theorem lift_83 (n : ℕ) (hr : n % 83 = 28) :
    83 ∣ numDerangements n ∧ (83^2 ∣ numDerangements n ↔ n % 6889 = 5008) := by
  obtain ⟨lo, hi⟩ := prime_square_lift (p:=83) (A:=55) (B:=6) (by decide) hr
    (by decide +kernel) (by decide +kernel)
  have test : 83 ∣ 55+6*(n/83) ↔ (n/83)%83=60 :=
    only_lift (by decide) (by decide +kernel)
  have rem := @Nat.mod_mul 83 83 n
  change n % 6889 = n%83 + 83*(n/83%83) at rem
  exact ⟨lo, (hi.trans test).trans (by omega)⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
/-- When n ≡ 1995 mod 2237, only the lift 2556649 is divisible by 2237². -/
theorem lift_2237 (n : ℕ) (hr : n % 2237 = 1995) :
    2237 ∣ numDerangements n ∧ (2237^2 ∣ numDerangements n ↔ n % 5004169 = 2556649) := by
  obtain ⟨lo, hi⟩ := prime_square_lift (p:=2237) (A:=1267) (B:=898) (by decide) hr
    (by decide +kernel) (by decide +kernel)
  have test : 2237 ∣ 1267+898*(n/2237) ↔ (n/2237)%2237=1142 :=
    only_lift (by decide) (by decide +kernel)
  have rem := @Nat.mod_mul 2237 2237 n
  change n % 5004169 = n%2237 + 2237*(n/2237%2237) at rem
  exact ⟨lo, (hi.trans test).trans (by omega)⟩

private theorem index_congr {u v q : ℕ} (h : u ≡ v [MOD q]) :
    (3*u^2+1) ≡ (3*v^2+1) [MOD q] := ((h.pow 2).mul_left 3).add_right 1

private theorem parameter_lifts {u p r s e v w : ℕ} (hp : 0 < p)
    (h : u%p=r ∨ u%p=s)
    (table : ∀ i : Fin p, ∀ b ∈ [r,s],
      (3*(b+p*i.val)^2+1) % (p*p) = e ↔ b+p*i.val=v ∨ b+p*i.val=w) :
    (3*u^2+1) % (p*p) = e ↔ u % (p*p) = v ∨ u % (p*p) = w := by
  have modIndex := index_congr (Nat.mod_modEq u (p*p))
  change (3*(u%(p*p))^2+1)%(p*p) = (3*u^2+1)%(p*p) at modIndex
  rw [← modIndex, Nat.mod_mul (a:=p) (b:=p) (x:=u)]
  exact table ⟨_, Nat.mod_lt (u/p) hp⟩ (u%p) (by simpa using h)

/-- An exact valuation criterion for both parameter roots at 83. -/
theorem parameter_83 (u : ℕ) (h : u%83=3 ∨ u%83=80) :
    83 ∣ numDerangements (3*u^2+1) ∧
    (83^2 ∣ numDerangements (3*u^2+1) ↔ u%6889=2576 ∨ u%6889=4313) := by
  have hr : (3*u^2+1)%83 = 28 := by
    rcases h with h | h
    · exact (index_congr (show u ≡ 3 [MOD 83] from h)).trans (by decide : (3*3^2+1) ≡ 28 [MOD 83])
    · exact (index_congr (show u ≡ 80 [MOD 83] from h)).trans (by decide : (3*80^2+1) ≡ 28 [MOD 83])
  obtain ⟨lo, hi⟩ := lift_83 _ hr
  exact ⟨lo, hi.trans (parameter_lifts (by decide) h (by decide +kernel))⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
/-- In both roots modulo 2237, exactly two parameter classes modulo 2237²
retain a second factor of 2237. -/
theorem parameter_2237 (u : ℕ) (h : u%2237=241 ∨ u%2237=1996) :
    2237 ∣ numDerangements (3*u^2+1) ∧
    (2237^2 ∣ numDerangements (3*u^2+1) ↔ u%5004169=1382707 ∨ u%5004169=3621462) := by
  have hr : (3*u^2+1)%2237 = 1995 := by
    rcases h with h | h
    · exact (index_congr (show u ≡ 241 [MOD 2237] from h)).trans (by decide : (3*241^2+1) ≡ 1995 [MOD 2237])
    · exact (index_congr (show u ≡ 1996 [MOD 2237] from h)).trans (by decide : (3*1996^2+1) ≡ 1995 [MOD 2237])
  obtain ⟨lo, hi⟩ := lift_2237 _ hr
  exact ⟨lo, hi.trans (parameter_lifts (by decide) h (by decide +kernel))⟩

/-- The first H2-admissible miss has an exact prime divisor, as does
every parameter congruent to 241 modulo 2237². -/
theorem progression_241 (u : ℕ) (h : u%5004169=241) :
    2237 ∣ numDerangements (3*u^2+1) ∧ ¬2237^2 ∣ numDerangements (3*u^2+1) ∧
    ∀ a : ℕ, numDerangements (3*u^2+1) ≠ a^2 := by
  have hr := (show u ≡ 241 [MOD 5004169] from h).of_dvd (by decide : 2237 ∣ 5004169)
  obtain ⟨lo, hi⟩ := parameter_2237 u (Or.inl hr)
  have high := fun h₂ => (show ¬(u%5004169=1382707 ∨ u%5004169=3621462) by omega) (hi.mp h₂)
  exact ⟨lo, high, not_square_of_exact_prime (by decide +kernel : Nat.Prime 2237) lo high⟩

/-- An explicit unbounded progression lying inside H2's index hypotheses. -/
theorem h2_progression_241 (k : ℕ) :
    let u := 241 + ((Nat.factorial 71)^2 * 2237^2)*k
    h2Index (3*u^2+1) ∧ 2237 ∣ numDerangements (3*u^2+1) ∧
      ¬2237^2 ∣ numDerangements (3*u^2+1) ∧
      ∀ a : ℕ, numDerangements (3*u^2+1) ≠ a^2 := by
  let M := (Nat.factorial 71)^2 * 2237^2
  let u := 241 + M*k
  change h2Index (3*u^2+1) ∧ _
  have hu : u ≡ 241 [MOD M] := Nat.add_modEq_left_iff.2 (dvd_mul_right M k)
  have qdiv (q : ℕ) (hq : 0 < q) (hb : q ≤ 71) : q^2 ∣ M :=
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hq hb) 2).trans (dvd_mul_right _ _)
  have small (q : ℕ) (hq : 0 < q) (hb : q ≤ 71) :
      (3*u^2+1) ≡ 174244 [MOD q] :=
    index_congr (hu.of_dvd ((dvd_pow_self q (by decide : 2 ≠ 0)).trans (qdiv q hq hb)))
  have rem8 := small 8 (by decide) (by decide)
  change (3*u^2+1)%8 = 4 at rem8
  have le : 241 ≤ u := Nat.le_add_right _ _
  have idx : 174244 ≤ 3*u^2+1 := by
    have := Nat.pow_le_pow_left le 2
    omega
  have hmod := hu.of_dvd (dvd_mul_left (2237^2) ((Nat.factorial 71)^2))
  refine ⟨⟨by omega, Nat.even_iff.2 (by omega), Or.inl rem8, ?_, ?_⟩, progression_241 u hmod⟩
  · intro p hbound hp hd
    have low := small p hp.pos hbound
    have high := index_congr (hu.of_dvd (qdiv p hp.pos hbound))
    change (3*u^2+1)%p=174244%p at low
    change (3*u^2+1)%(p^2)=174244%(p^2) at high
    rw [low] at hd
    rw [high]
    exact offsets_miss_241.1.2.2.2.1 p hbound hp hd
  · intro p hlist hd
    have prime : p.Prime ∧ ¬p ∣ 3 := by
      rcases hlist with h|h|h|h|h|h|h|h <;> subst p <;> decide
    simp only [Nat.add_sub_cancel] at hd ⊢
    have hpu := prime.1.dvd_of_dvd_pow ((prime.1.dvd_mul.mp hd).resolve_left prime.2)
    exact (pow_dvd_pow_of_dvd hpu 2).trans (dvd_mul_left _ _)

/-- A pilot for the remaining cases: at 281, 17 divides u+8 and detects a nonsquare. -/
theorem offset_eight_at_281 :
    17 ∣ 281+8 ∧ ¬IsSquare (signedResidue 17 ((3*281^2+1)%17)) := by
  refine ⟨by decide, ?_⟩
  intro hs
  obtain ⟨x, hx⟩ := hs.exists_sq
  exact (by decide +kernel : ∀ x : ZMod 17, signedResidue 17 ((3*281^2+1)%17) ≠ x^2) x hx

end A000166.RoundNine
