import Sub17
import Strata17

namespace A000166.Quad.R17
open QuadLift R13 R14 R15 R16

def residual (a b c d : ℕ) :=
    at7560 a b c d ∧ pass9 a b c d = true ∧ survivors a b c d ∧
    ¬ strata (a%36) (b%36) (c%36) (d%36) ∧
    (a%36,b%36,c%36,d%36) ∉ new36 ∧
    (∀ z ∈ grid, ¬ inside (a%36) (b%36) (c%36) (d%36) z) ∧
    (special a b c d → ∀ t ∈ paths bBundle17, ¬ (∀ u ∈ t, sub a b c d u))

theorem special_mod (i j k l : ℕ) :
    special (i%7560) (j%7560) (k%7560) (l%7560) ↔ special i j k l := by
  unfold special
  rw [reduceDot 7560 5 _ _ _ _ _ _ _ _ (by decide)]

theorem reach17 : covers 7560 residual := by
  intro i j k l hc
  obtain ⟨ha,hb⟩ := reach7560Nine i j k l hc
  refine ⟨ha,hb,?_,?_,?_,?_,?_⟩
  · simp only [survivors,Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 7560),
      Nat.mod_mod_of_dvd _ (by decide : 36 ∣ 7560)]
    exact ⟨avoid12 i j k l hc,avoid36 i j k l hc⟩
  · simp only [Nat.mod_mod_of_dvd _ (by decide : 36 ∣ 7560)]
    exact noStrata i j k l hc
  · simp only [Nat.mod_mod_of_dvd _ (by decide : 36 ∣ 7560)]
    exact noNew i j k l hc
  · simp only [Nat.mod_mod_of_dvd _ (by decide : 36 ∣ 7560)]
    exact avoidGrid i j k l hc
  · intro h z hz
    exact skipSub i j k l hc ((special_mod _ _ _ _).mp h) z hz

def Rest17 := ∀ a b c d : ℕ, a < 7560 → b < 7560 → c < 7560 → d < 7560 →
    residual a b c d → (a,b,c,d) ∉ listed → (a,b,c,d) ∉ tested → (a,b,c,d) ∉ extra →
    empty11 a b c d

theorem finish17 (h : Rest17) : FrontCover := by
  let P : Region := fun a b c d => a < 7560 ∧ b < 7560 ∧ c < 7560 ∧ d < 7560 ∧ residual a b c d
  have hp : covers 7560 P := by
    intro i j k l hc
    exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),
      Nat.mod_lt _ (by decide),reach17 i j k l hc⟩
  have hs : ∀ a b c d, P a b c d → checkChildren 7560 11 a b c d pre11 dest = true := by
    rintro a b c d ⟨ha,hb,hc,hd,hr⟩
    apply localBack
    intro hl
    by_cases ht : (a,b,c,d) ∈ tested
    · exact noChildren a b c d ht
    by_cases he : (a,b,c,d) ∈ extra
    · exact noExtra a b c d he
    exact h a b c d ha hb hc hd hr hl ht he
  have ht := advance_sparse (M := 7560) (t := 11) dest (by decide) (by decide)
    (verified 83160 _ valid83160) hp hs
  intro i j k l hc
  simpa only [dest,List.contains_eq_mem,decide_eq_true_eq] using ht i j k l hc

theorem iff_if_rest17 (h : Rest17) (u : ℕ) (hu : 0 < u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17) :
    (∃ a : ℕ, numDerangements (3 * u ^ 2 + 1) = a ^ 2) ↔ u = 1 :=
  iffFromFront (finish17 h) u hu hp

theorem prime_if_rest17 (h : Rest17) (u a : ℕ) (hu : 1 < u)
    (hs : numDerangements (3 * u ^ 2 + 1) = a ^ 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ 19 ≤ p :=
  primeFromFront (finish17 h) u a hu hs

end A000166.Quad.R17
