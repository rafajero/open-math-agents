import A000166Round9

/-!
# A000166, round 10 — residual classes for the full square target

The definition of H2 is transcribed verbatim from the project's R1 source
(Git blob e930f2302efdacf264f04ca366a1aa53f4b9e660). All indices are allowed.
-/
namespace A000166.RoundTen

open A000166.RoundEight (signedResidue signedResidue_spec)
open A000166.RoundNine (h2Index prime_square_lift lift_83 lift_2237)

def H2 : Prop :=
  ∀ n a : ℕ, 10000 < n → Even n → (n % 8 = 4 ∨ n % 8 = 6) → 1 < a →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    numDerangements n ≠ a ^ 2

/-- Convert a calibration of the two signed residues into an index criterion.
The finite table describes the unique quotient class giving a second factor. -/
theorem calibrated_lift {p r A B z e n : ℕ} (hp : 0 < p) (hr : n%p=r)
    (ha : signedResidue (p^2) r = ((p*A : ℕ) : ZMod (p^2)))
    (hb : signedResidue (p^2) (p+r) = ((p*(A+B) : ℕ) : ZMod (p^2)))
    (table : ∀ j : Fin p, p ∣ A+B*j.val ↔ j.val=z) (he : r+p*z=e) :
    p ∣ numDerangements n ∧ (p^2 ∣ numDerangements n ↔ n%(p*p)=e) := by
  obtain ⟨lo, hi⟩ := prime_square_lift hp hr ha hb
  have eq := ((Nat.mod_modEq (n/p) p).mul_left B).add_left A
  have hh : p ∣ A+B*(n/p) ↔ (n/p)%p=z := (eq.dvd_iff (dvd_refl p)).symm.trans (table ⟨_, Nat.mod_lt (n/p) hp⟩)
  refine ⟨lo, (hi.trans hh).trans ?_⟩
  rw [Nat.mod_mul, hr, ← he]
  constructor
  · intro h
    rw [h]
  · intro h
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)

private theorem lift_83_one (n : ℕ) (h : n%83=1) :
    83 ∣ numDerangements n ∧ (83^2 ∣ numDerangements n ↔ n%6889=1) :=
  calibrated_lift (A:=0) (B:=26) (z:=0) (by decide) h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
private theorem lift_2237_one (n : ℕ) (h : n%2237=1) :
    2237 ∣ numDerangements n ∧ (2237^2 ∣ numDerangements n ↔ n%5004169=1) :=
  calibrated_lift (A:=0) (B:=541) (z:=0) (by decide) h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
private theorem lift_2237_twenty (n : ℕ) (h : n%2237=20) :
    2237 ∣ numDerangements n ∧ (2237^2 ∣ numDerangements n ↔ n%5004169=2948386) :=
  calibrated_lift (A:=1916) (B:=338) (z:=1318) (by decide) h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

/-- Explicit prime and prime-square tests, independent of the parametrization of n. -/
def residualIndex (n : ℕ) : Prop :=
  IsSquare (signedResidue 83 (n%83)) ∧ IsSquare (signedResidue 2237 (n%2237)) ∧
  (n%83=1 → n%6889=1) ∧ (n%83=28 → n%6889=5008) ∧
  (n%2237=1 → n%5004169=1) ∧ (n%2237=20 → n%5004169=2948386) ∧
  (n%2237=1995 → n%5004169=2556649)

private theorem required_lift {p n a r e : ℕ} (hp : p.Prime)
    (sq : numDerangements n=a^2)
    (lift : n%p=r → p ∣ numDerangements n ∧ (p^2 ∣ numDerangements n ↔ n%(p*p)=e)) :
    n%p=r → n%(p*p)=e := by
  intro h
  obtain ⟨lo, hi⟩ := lift h
  rw [sq] at lo hi
  exact hi.mp (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow lo) 2)

/-- Every even square value passes both local filters. -/
theorem square_forces_residual {n a : ℕ} (he : Even n) (hs : numDerangements n=a^2) :
    residualIndex n := by
  have ordinary (p : ℕ) : IsSquare (signedResidue p (n%p)) := by
    rw [signedResidue_spec]
    exact A000166.RoundSeven.ordinary_square_residue p n a he hs
  have h83 : Nat.Prime 83 := by decide
  have h2237 : Nat.Prime 2237 := by decide +kernel
  exact ⟨ordinary _, ordinary _, required_lift h83 hs (lift_83_one n),
    required_lift h83 hs (lift_83 n), required_lift h2237 hs (lift_2237_one n),
    required_lift h2237 hs (lift_2237_twenty n), required_lift h2237 hs (lift_2237 n)⟩

/-- Remaining cases of R1.H2, retaining all its original hypotheses. -/
def residualH2 : Prop :=
  ∀ n a : ℕ, h2Index n → 1<a → residualIndex n → numDerangements n ≠ a^2

/-- An equivalence with the full statement. The residual assertion is open. -/
theorem h2_iff_residual : H2 ↔ residualH2 := by
  constructor
  · intro h n a hn ha _
    obtain ⟨hb,he,hm,hsmall,hindex⟩ := hn
    exact h n a hb he hm ha hsmall hindex
  · intro h n a hb he hm ha hsmall hindex hs
    exact h n a ⟨hb,he,hm,hsmall,hindex⟩ ha (square_forces_residual he hs) hs

/-- A genuine H2 index outside n=3u²+1, eliminated by the modulus 83². -/
theorem outside_branch_10652 :
    h2Index 10652 ∧ (∀ u : ℕ, 10652 ≠ 3*u^2+1) ∧
      (∀ a : ℕ, numDerangements 10652 ≠ a^2) := by
  refine ⟨⟨by decide, by decide, by decide, ?_, ?_⟩, fun u => by omega, ?_⟩
  · intro p hb hp hd
    have tab : ∀ i : Fin 72, i.val.Prime → signedResidue i.val (10652%i.val) ≠ 0 :=
      by decide +kernel
    have hz := (ZMod.natCast_eq_zero_iff _ p).2 hd
    exact (tab ⟨p, by omega⟩ hp (by simp [signedResidue_spec, hz])).elim
  · intro p hp
    rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> decide
  · intro a hs
    have pass := square_forces_residual (by decide : Even 10652) hs
    exact (by decide : 10652%6889≠5008) (pass.2.2.2.1 (by decide))

end A000166.RoundTen
