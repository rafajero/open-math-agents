import Families18
import Gains18
import Other18

namespace A000166.Quad.R18
open QuadLift R13 R14 R15 R16 R17

def remaining18 (a b c d : ℕ) :=
  residual a b c d ∧ ¬ multiples12 a b c d ∧
  (a%36,b%36,c%36,d%36) ∉ psPilot ∧
  encodeP a b c d ∉ codes17 ∧ encodeP a b c d ∉ keys18 ∧ encodeP a b c d ∉ keys4

theorem reach18 : covers 7560 remaining18 := by
  intro i j k l hc
  refine ⟨reach17 i j k l hc,?_,?_,noCode i j k l hc,noGain i j k l hc,noFour i j k l hc⟩
  · simp only [multiples12,Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 7560)]
    exact not12 i j k l hc
  · simp only [Nat.mod_mod_of_dvd _ (by decide : 36 ∣ 7560)]
    exact pilot_cut i j k l hc

def outcome (a b c d : ℕ) :=
  empty11 a b c d ∨
  (special a b c d ∧ ∃ us, drive (real3 a b c d) ref3 us (2^1331-1) = true) ∨
  (∃ us, drive (real4 a b c d) ref4 us (2^14641-1) = true)

def Rest18 := ∀ a b c d : ℕ, a < 7560 → b < 7560 → c < 7560 → d < 7560 →
    remaining18 a b c d → (a,b,c,d) ∉ listed → (a,b,c,d) ∉ tested → (a,b,c,d) ∉ extra →
    outcome a b c d

theorem finish18 (h : Rest18) : FrontCover := by
  intro i j k l hc
  have h0 := h _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (reach18 i j k l hc)
  have h1 : checkChildren 7560 11 (i%7560) (j%7560) (k%7560) (l%7560) pre11 dest = true := by
    apply localBack
    intro hl
    by_cases ht : (i%7560,j%7560,k%7560,l%7560) ∈ tested
    · exact noChildren _ _ _ _ ht
    by_cases he : (i%7560,j%7560,k%7560,l%7560) ∈ extra
    · exact noExtra _ _ _ _ he
    rcases h0 hl ht he with hz|⟨hs,u,hu⟩|⟨u,hu⟩
    · exact hz
    · exact False.elim (exclude3 i j k l hc ((special_mod _ _ _ _).mp hs) u hu)
    · exact False.elim (exclude4 i j k l hc u hu)
  have h2 := oneStep (M:=7560) (t:=11) _ (by decide) (by decide)
    (verified 83160 _ valid83160) dest hc h1
  simpa only [here,dest,List.contains_eq_mem,decide_eq_true_eq] using h2

theorem iff_if_rest18 (h : Rest18) (u : ℕ) (hu : 0 < u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17) :
    (∃ a : ℕ, numDerangements (3 * u ^ 2 + 1) = a ^ 2) ↔ u = 1 :=
  iffFromFront (finish18 h) u hu hp

theorem prime_if_rest18 (h : Rest18) (u a : ℕ) (hu : 1 < u)
    (hs : numDerangements (3 * u ^ 2 + 1) = a ^ 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ 19 ≤ p :=
  primeFromFront (finish18 h) u a hu hs

end A000166.Quad.R18
