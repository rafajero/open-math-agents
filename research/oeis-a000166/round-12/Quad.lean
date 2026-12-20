import A166Core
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
