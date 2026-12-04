import A000166Round10H2

/-! A prime-square obstruction chosen from a parameter that passes all preceding filters. -/
namespace A000166.RoundTen
open A000166.RoundEight (signedResidue signedResidue_spec)
open A000166.RoundNine (h2Index not_square_of_exact_prime)

private def advance (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | steps+1, j, v => advance q steps (j+1) ((1+q-((j+1)*v)%q)%q)

private theorem advance_spec (q : ℕ) (hq : 0<q) (steps j v : ℕ)
    (hv : (v : ZMod q) = signedResidue q j) :
    (advance q steps j v : ZMod q) = signedResidue q (j+steps) := by
  induction steps generalizing j v with
  | zero => simpa [advance] using hv
  | succ s ih =>
    rw [advance, show j+(s+1)=j+1+s by omega]
    apply ih
    have bound := Nat.mod_lt ((j+1)*v) hq
    simp only [ZMod.natCast_mod, Nat.cast_sub (by omega : ((j+1)*v)%q ≤ 1+q),
      Nat.cast_add, Nat.cast_one, ZMod.natCast_self, add_zero, Nat.cast_mul, hv, signedResidue]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem samples_17627 :
    signedResidue (17627^2) 10190 = ((17627*351 : ℕ) : ZMod (17627^2)) ∧
    signedResidue (17627^2) (17627+10190) = ((17627*(351+14583) : ℕ) : ZMod (17627^2)) := by
  have a := advance_spec (17627^2) (by decide) 10190 0 1 rfl
  have first : advance (17627^2) 10190 0 1 = 6187077 := by decide +kernel
  rw [first] at a
  change (6187077 : ZMod (17627^2)) = signedResidue (17627^2) 10190 at a
  have b := advance_spec (17627^2) (by decide) 17627 10190 6187077 a
  have next : advance (17627^2) 17627 10190 6187077 = 263241618 := by decide +kernel
  rw [next] at b
  exact ⟨a.symm, b.symm⟩

private theorem simple_root_table {p A B z : ℕ} (hp : p.Prime)
    (hB : ¬p ∣ B) (hz : p ∣ A+B*z) (hlt : z<p) :
    ∀ i : Fin p, p ∣ A+B*i.val ↔ i.val=z := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hB' : (B : ZMod p) ≠ 0 := fun h => hB ((ZMod.natCast_eq_zero_iff _ _).1 h)
  intro i
  constructor
  · intro hi
    have hu := (ZMod.natCast_eq_zero_iff _ _).2 hi
    have hv := (ZMod.natCast_eq_zero_iff _ _).2 hz
    push_cast at hu hv
    have he : (i.val : ZMod p) = (z : ZMod p) :=
      mul_left_cancel₀ hB' (add_left_cancel (hu.trans hv.symm))
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 he
    simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt hlt] using h
  · intro hi
    simpa [hi] using hz

private theorem prime_17627 : Nat.Prime 17627 := by
  refine Nat.prime_def_le_sqrt.2 ⟨by decide, ?_⟩
  intro m hm hb
  have hmax : Nat.sqrt 17627 < 133 := Nat.sqrt_lt.2 (by decide)
  have checked : ∀ i : Fin 133, 2 ≤ i.val → ¬i.val ∣ 17627 := by decide +kernel
  exact checked ⟨m, by omega⟩ hm

/-- The valuation at 17627 is exactly one in 17626 of the 17627 lifts of this root. -/
theorem lift_17627 (n : ℕ) (hr : n%17627=10190) :
    17627 ∣ numDerangements n ∧ (17627^2 ∣ numDerangements n ↔ n%310711129=126889336) :=
  calibrated_lift (A:=351) (B:=14583) (z:=7198) (by decide) hr
    samples_17627.1 samples_17627.2
    (simple_root_table prime_17627 (by decide) (by decide) (by decide)) (by decide)

private theorem index_congr {u v q : ℕ} (h : u ≡ v [MOD q]) :
    (3*u^2+1) ≡ (3*v^2+1) [MOD q] := ((h.pow 2).mul_left 3).add_right 1

private theorem index_expand (b k : ℕ) :
    3*(b+17627*k)^2+1 ≡ (3*b^2+1)+17627*((6*b)*k) [MOD 310711129] := by
  rw [show 3*(b+17627*k)^2+1 =
    ((3*b^2+1)+17627*((6*b)*k))+(3*k^2)*310711129 by ring]
  exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)

private theorem unique_parameter_lift (b k z : ℕ) (hk : k<17627) (hz : z<17627)
    (hg : Nat.gcd 17627 (6*b)=1)
    (hroot : 3*(b+17627*z)^2+1 ≡ 126889336 [MOD 310711129]) :
    (3*(b+17627*k)^2+1)%310711129=126889336 ↔ k=z := by
  constructor
  · intro h
    have he : 3*(b+17627*k)^2+1 ≡ 126889336 [MOD 310711129] := h
    have hlin := (index_expand b k).symm.trans (he.trans (hroot.symm.trans (index_expand b z)))
    have hc : (6*b)*k ≡ (6*b)*z [MOD 17627] :=
      Nat.ModEq.mul_left_cancel' (by decide : 17627≠0) (Nat.ModEq.add_left_cancel' _ hlin)
    have hkz := Nat.ModEq.cancel_left_of_coprime hg hc
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hz] using hkz
  · rintro rfl
    exact hroot

private theorem digit_pair {b c k j : ℕ} (hb : b<17627) (hc : c<17627) :
    b+17627*k=c+17627*j ↔ b=c ∧ k=j := by
  constructor
  · intro h
    have m := congrArg (fun x : ℕ => x%17627) h
    have m' : b=c := by simpa [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] using m
    subst c
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by decide : 0<17627) (Nat.add_left_cancel h)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- On the two parameter roots, exactly two lifts can retain a second factor. -/
theorem parameter_17627 (u : ℕ) (hu : u%17627=1091 ∨ u%17627=16536) :
    17627 ∣ numDerangements (3*u^2+1) ∧
    (17627^2 ∣ numDerangements (3*u^2+1) ↔ u%310711129=21909270 ∨ u%310711129=288801859) := by
  have hr : (3*u^2+1)%17627=10190 := by
    rcases hu with h|h
    · exact (index_congr (show u ≡ 1091 [MOD 17627] from h)).trans
        (by decide : (3*1091^2+1) ≡ 10190 [MOD 17627])
    · exact (index_congr (show u ≡ 16536 [MOD 17627] from h)).trans
        (by decide : (3*16536^2+1) ≡ 10190 [MOD 17627])
  obtain ⟨lo, hi⟩ := lift_17627 _ hr
  refine ⟨lo, hi.trans ?_⟩
  have modIndex := index_congr (Nat.mod_modEq u 310711129)
  change (3*(u%310711129)^2+1)%310711129 = (3*u^2+1)%310711129 at modIndex
  have rem := @Nat.mod_mul 17627 17627 u
  change u%310711129=u%17627 + 17627*(u/17627%17627) at rem
  rw [← modIndex, rem]
  let k := u/17627%17627
  have hk : k<17627 := Nat.mod_lt _ (by decide)
  change ((3*(u%17627+17627*k)^2+1)%310711129=126889336) ↔ _
  rcases hu with h|h
  · rw [h, unique_parameter_lift 1091 k 16384 hk (by decide) (by decide) (by decide)]
    change k=16384 ↔ 1091+17627*k=16536+17627*1242 ∨ 1091+17627*k=1091+17627*16384
    rw [digit_pair (by decide) (by decide), digit_pair (by decide) (by decide)]
    simp only [show ¬(1091=16536) by decide, eq_self, false_and, true_and, false_or]
  · rw [h, unique_parameter_lift 16536 k 1242 hk (by decide) (by decide) (by decide)]
    change k=1242 ↔ 16536+17627*k=16536+17627*1242 ∨ 16536+17627*k=1091+17627*16384
    rw [digit_pair (by decide) (by decide), digit_pair (by decide) (by decide)]
    simp only [show ¬(16536=1091) by decide, eq_self, false_and, true_and, or_false]

/-- All ordinary prime-divisor tests on both neighbours of u at shift eight. -/
def passesEight (u : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p ∣ u-8 ∨ p ∣ u+8) → IsSquare (signedResidue p ((3*u^2+1)%p))

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
/-- The least remaining parameter is inside H2 and passes the offset-8 and
two-prime residual filters, yet has an exact prime divisor. -/
theorem case_1091 :
    h2Index 3570844 ∧ passesEight 1091 ∧ residualIndex 3570844 ∧
    17627 ∣ numDerangements 3570844 ∧ ¬17627^2 ∣ numDerangements 3570844 ∧
    ∀ a : ℕ, numDerangements 3570844 ≠ a^2 := by
  have hindex : h2Index 3570844 := by
    refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro p hb hp hd
      have tab : ∀ i : Fin 72, i.val.Prime →
          signedResidue i.val (3570844%i.val) = 0 → i.val=3 := by decide +kernel
      have hz := (ZMod.natCast_eq_zero_iff _ p).2 hd
      have h := tab ⟨p, by omega⟩ hp (by simp [signedResidue_spec, hz])
      change p=3 at h
      subst p
      decide +kernel
    · intro p hp
      rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> decide
  have offset : passesEight 1091 := by
    intro p hp hd
    change p ∣ 1083 ∨ p ∣ 1099 at hd
    have known : p=3 ∨ p=7 ∨ p=19 ∨ p=157 := by
      rcases hd with h|h
      · change p ∣ 3*19^2 at h
        rcases hp.dvd_mul.mp h with h3|h19
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3)
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
            (hp.dvd_of_dvd_pow h19))))
      · change p ∣ 7*157 at h
        rcases hp.dvd_mul.mp h with h7|h157
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7))
        · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h157)))
    rcases known with h|h|h|h <;> subst p
    · exact ⟨0, by decide +kernel⟩
    · exact ⟨3, by decide +kernel⟩
    · exact ⟨6, by decide +kernel⟩
    · exact ⟨67, by decide +kernel⟩
  have pass : residualIndex 3570844 := by
    refine ⟨⟨10, ?_⟩, ⟨511, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨lo, hi⟩ := lift_17627 3570844 (by decide)
  have high := fun h => (by decide : 3570844%310711129≠126889336) (hi.mp h)
  exact ⟨hindex, offset, pass, lo, high, not_square_of_exact_prime prime_17627 lo high⟩

/-- The newly discovered root further refines the full H2 equivalence. -/
theorem h2_iff_with_17627 :
    H2 ↔ ∀ n a : ℕ, h2Index n → 1<a → residualIndex n →
      (n%17627=10190 → n%310711129=126889336) → numDerangements n≠a^2 := by
  rw [h2_iff_residual]
  constructor
  · intro h n a hn ha hres _
    exact h n a hn ha hres
  · intro h n a hn ha hres hs
    apply h n a hn ha hres _ hs
    intro hr
    obtain ⟨lo, hi⟩ := lift_17627 n hr
    rw [hs] at lo hi
    exact hi.mp (pow_dvd_pow_of_dvd (prime_17627.dvd_of_dvd_pow lo) 2)

end A000166.RoundTen
