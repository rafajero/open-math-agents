import Lookup
import Local

namespace A000166.Quad.R16
open QuadLift R13 R14 R15

def fast180 (cut a b c d : ℕ) :=
  walkBits (fun n =>
    let u := decode4 7 n
    run dest 1260 path14 (a+180*u.1) (b+180*u.2.1) (c+180*u.2.2.1) (d+180*u.2.2.2))
    2401 ((quick cut a b c d rules1260 (2^2401-1)) % 2^2401)

def fastBlock (cut a b c d : ℕ) :=
  checkChildren 36 5 a b c d (pack 5 rules180) (gated (fast180 cut))

theorem quickEq (cut a b c d : ℕ) (hc : cut ≤ 7) :
    fast180 cut a b c d = run dest 180 tail15 a b c d := by
  have e : quick cut a b c d rules1260 (2^2401-1) % 2^2401 =
      mask 180 7 a b c d (pack 7 rules1260) (2^2401-1) % 2^2401 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases h : j < 2401
    · rw [quickBit cut a b c d j hc h rules1260 ok1260 _ (2^2401-1) rfl]
    · simp only [decide_eq_false h,Bool.false_and]
  unfold fast180
  unfold tail15
  rw [run]
  unfold checkChildren
  rw [show (7:ℕ)^4 = 2401 by decide]
  rw [e]

theorem fastEq (cut : ℕ) (hc : cut ≤ 7) : fastBlock cut = block := by
  have e : fast180 cut = run dest 180 tail15 := funext fun a => funext fun b =>
    funext fun c => funext fun d => quickEq cut a b c d hc
  unfold fastBlock block
  rw [e]

end A000166.Quad.R16
