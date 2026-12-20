import Chain
namespace A000166.Quad
def walkBits (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, m =>
    if m = 0 then true else
    p m.log2 && walkBits p fuel (m % 2^m.log2)
theorem visitBit (p : ℕ → Bool) (fuel m : ℕ)
    (hz : m < 2^fuel) (hv : walkBits p fuel m = true)
    (n : ℕ) (hb : m.testBit n = true) : p n = true := by
  induction fuel generalizing m with
  | zero =>
    simp at hz
    simp [hz] at hb
  | succ k ih =>
    have hn : m ≠ 0 := by intro e; simp [e] at hb
    rw [walkBits,if_neg hn,Bool.and_eq_true] at hv
    by_cases h : n = m.log2
    · rw [h]; exact hv.1
    have hl : n < m.log2 := by
      by_contra! hle
      have e := Nat.testBit_lt_two_pow ((Nat.log2_lt hn).mp (show m.log2 < n by omega))
      simp [e] at hb
    have ht := Nat.mod_lt m (show 0 < 2^m.log2 by positivity)
    have he : m.log2 ≤ k := Nat.le_of_lt_succ ((Nat.log2_lt hn).mpr hz)
    apply ih _ (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) he)) hv.2
    simp [Nat.testBit_mod_two_pow,hl,hb]

def checkChildren (M t a b c d : ℕ) (rules : List Entry) (q : ℕ → ℕ → ℕ → ℕ → Bool) :=
  walkBits (fun n =>
    let u := decode4 t n
    q (a+M*u.1) (b+M*u.2.1) (c+M*u.2.2.1) (d+M*u.2.2.2))
    (t^4) ((mask M t a b c d rules (2^(t^4)-1)) % 2^(t^4))

theorem advance_sparse {M t : ℕ} {P : Region} {rs : List Filter}
    (q : ℕ → ℕ → ℕ → ℕ → Bool)
    (hm : 0 < M) (ht : 0 < t) (hv : valid (M*t) rs)
    (hp : covers M P)
    (hs : ∀ a b c d, P a b c d → checkChildren M t a b c d (pack t rs) q = true) :
    covers (M*t) (fun a b c d => q a b c d = true) := by
  refine advance (Q := fun a b c d => q a b c d = true) hm ht hv hp ?_
  intro a b c d h n hn hb
  have hh := hs a b c d h
  unfold checkChildren at hh
  exact visitBit _ _ _ (Nat.mod_lt _ (by positivity)) hh n
    (by simp [Nat.testBit_mod_two_pow,hn,hb])
end A000166.Quad
