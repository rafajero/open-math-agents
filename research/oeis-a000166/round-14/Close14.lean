import Good14
import Back14
namespace A000166.Quad.R14
open R13

def EmptyRest : Prop :=
  ∀ a b c d : ℕ, a < 7560 → b < 7560 → c < 7560 → d < 7560 →
    at7560 a b c d → (a,b,c,d) ∉ listed → empty11 a b c d

theorem fromEmpty (e : EmptyRest) : FrontCover := by
  let P : Region := fun a b c d => a < 7560 ∧ b < 7560 ∧ c < 7560 ∧ d < 7560 ∧ at7560 a b c d
  have hp : covers 7560 P :=
    fun i j k l hc => ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
      Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),reach7560 i j k l hc⟩
  have ht := advance_sparse (M := 7560) (t := 11) dest (by decide) (by decide)
    (verified 83160 _ valid83160) hp
    (fun a b c d h => localBack a b c d (e a b c d h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2))
  intro i j k l hc
  simpa only [dest,List.contains_eq_mem,decide_eq_true_eq] using ht i j k l hc

theorem iffOfEmpty (e : EmptyRest) (u : ℕ) (hu : 0 < u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17) :
    (∃ a : ℕ, numDerangements (3*u^2+1) = a^2) ↔ u = 1 :=
  iffFromFront (fromEmpty e) u hu hp

theorem primeOfEmpty (e : EmptyRest) (u a : ℕ) (hu : 1 < u)
    (hs : numDerangements (3*u^2+1) = a^2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ 19 ≤ p :=
  primeFromFront (fromEmpty e) u a hu hs
end A000166.Quad.R14
