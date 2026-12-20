import Cosets
namespace A000166.Quad
theorem row_allowed (q squares row n : ℕ) (hq : 0 < q)
    (hv : checkedSquareRow q squares row = true)
    (hs : IsSquare (signedRem q (n % q) : ZMod q)) :
    row.testBit (n % q) = true := by
  simp only [checkedSquareRow, Bool.and_eq_true] at hv
  obtain ⟨a,ha⟩ := hs
  let : NeZero q := ⟨hq.ne'⟩
  have hx : (signedRem q (n%q) : ZMod q) = ((a.val ^ 2 : ℕ) : ZMod q) := by
    rw [Nat.cast_pow,ZMod.natCast_zmod_val,sq]; exact ha
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hx
  have hlt (r : ℕ) : signedRem q r < q := by cases r <;> exact Nat.mod_lt _ hq
  rw [Nat.mod_eq_of_lt (hlt _)] at hmod
  apply scanSquareRow_member q squares row q 0 (n % q) hv.2 (by omega) (by simpa using Nat.mod_lt n hq)
  rw [hmod]
  exact List.all_eq_true.mp hv.1 a.val (List.mem_range.mpr a.val_lt)

theorem allowed_logs (R : MixedRule) (γ δ i j k l : ℕ)
    (hv : R.valid 25 49 = true) (hγ : (R.g : ZMod R.q) ^ γ = 169)
    (hδ : (R.g : ZMod R.q) ^ δ = 289)
    (ha : Allowed R.q (index i j k l % R.q)) :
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
    refine ⟨row_allowed R.q R.squares R.row n hq hr ha.1, ?_⟩
    intro eq
    exact decide_eq_false (ha.2 eq)
  have ok := List.all_eq_true.mp ht (e % R.f) (List.mem_range.mpr (Nat.mod_lt _ hf))
  change (R.keep.testBit (e % R.f % R.d) ||
    !(primeIndexAllowed R.q R.row ((3 * (g ^ (e % R.f)).val + 1) % R.q))) = true at ok
  rw [← hnq, allowed] at ok
  simpa only [Nat.mod_mod_of_dvd e hd, Bool.not_true, Bool.or_false] using ok
theorem projected (R : MixedRule) (γ δ i j k l M : ℕ)
    (hv : R.valid 25 49 = true) (hγ : (R.g : ZMod R.q) ^ γ = 169)
    (hδ : (R.g : ZMod R.q) ^ δ = 289)
    (hq : 1 < R.q) (hb : R.q ≤ 47521) (hp : Period R.q (R.q-1))
    (hd : R.d ∣ M) (hc : Admissible M i j k l) :
    R.keep.testBit ((R.alpha*i+R.beta*j+γ*k+δ*l)%R.d) = true := by
  obtain ⟨x,_,y,_,z,_,w,_,ha⟩ := hc R.q hq hb hp
  have h := allowed_logs R γ δ _ _ _ _ hv hγ hδ ha
  have he (u v : ℕ) : u + M*v ≡ u [MOD R.d] := by
    show (u + M*v)%R.d = u%R.d
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd v), Nat.add_zero,Nat.mod_mod]
  have e := ((((he i x).mul_left R.alpha).add ((he j y).mul_left R.beta)).add
    ((he k z).mul_left γ)).add ((he l w).mul_left δ)
  unfold Nat.ModEq at e
  rwa [e] at h
end A000166.Quad
