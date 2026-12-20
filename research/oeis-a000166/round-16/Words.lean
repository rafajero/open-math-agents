import Blocks

namespace A000166.Quad.R16
open QuadLift R13 R14 R15

/-- Store n words of width w, starting with the least significant word. -/
def storeWords (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => storeWords w f n ||| ((f n % 2^w) <<< (w*n))

def fetch (w table i : ℕ) := (table >>> (w*i)) % 2^w

theorem storedBit (w : ℕ) (f : ℕ → ℕ) (n j : ℕ) (hj : w*n ≤ j) :
    (storeWords w f n).testBit j = false := by
  induction n with
  | zero => simp [storeWords]
  | succ n ih =>
    rw [Nat.mul_succ] at hj
    rw [storeWords,Nat.testBit_or,ih (by omega),Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
    simp [show ¬ j - w*n < w by omega]

theorem fetch_eq (w : ℕ) (f : ℕ → ℕ) (n i : ℕ) (hi : i < n) :
    fetch w (storeWords w f n) i = f i % 2^w := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n
    · subst i
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [fetch,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,storeWords,
        Nat.testBit_or,storedBit w f n _ (Nat.le_add_right _ _),Nat.testBit_shiftLeft]
      simp
    · have lt : i < n := by omega
      rw [← ih lt]
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [fetch,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,storeWords,
        Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases hj : j < w
      · have h := Nat.mul_le_mul_left w lt
        rw [Nat.mul_succ] at h
        simp [show ¬ w*i+j ≥ w*n by omega]
      · simp [hj]

def signature (r : Filter) (x : ℕ) :=
  storeWords 1 (fun h => if r.keep.testBit ((x+180*h)%r.d) then 1 else 0) 7

theorem sig_bit (r : Filter) (x h : ℕ) (hh : h < 7) :
    (signature r x).testBit h = r.keep.testBit ((x+180*h)%r.d) := by
  have e := congrArg (fun v : ℕ => v.testBit 0)
    (fetch_eq 1 (fun h => if r.keep.testBit ((x+180*h)%r.d) then 1 else 0) 7 h hh)
  simp [fetch] at e
  unfold signature
  rw [e]
  cases r.keep.testBit ((x+180*h)%r.d) <;> decide

theorem sig_bound (r : Filter) (x : ℕ) : signature r x < 128 := by
  by_contra! h
  have hn : signature r x ≠ 0 := by omega
  have hl : 7 ≤ (signature r x).log2 := by
    by_contra! he
    exact (Nat.not_lt.mpr h) ((Nat.log2_lt hn).mp he)
  have e := storedBit 1 (fun h => if r.keep.testBit ((x+180*h)%r.d) then 1 else 0)
    7 (signature r x).log2 (by omega)
  exact Bool.noConfusion ((Nat.testBit_log2 hn).symm.trans e)

theorem rotate (r : Filter) (hd : r.d ∣ 1260) (x h : ℕ) (hh : h < 7) :
    (signature r ((x+180)%r.d)).testBit h = (signature r x).testBit ((h+1)%7) := by
  rw [sig_bit _ _ _ hh,sig_bit _ _ _ (Nat.mod_lt _ (by decide)), Nat.mod_add_mod]
  by_cases ht : h+1 < 7
  · rw [Nat.mod_eq_of_lt ht,show x+180+180*h = x+180*(h+1) by omega]
  · have : h = 6 := by omega
    subst h
    rw [show x+180+180*6 = x+1260 by omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
    simp

end A000166.Quad.R16
