import Signs
import Negative14

namespace A000166.Quad.R15
open R13 R14

def filtered (p : Region) : Region := fun a b c d => p a b c d ∧ pass9 a b c d = true

theorem keepNine {M : ℕ} {p : Region} (hM : 180 ∣ M) (hp : covers M p) :
    covers M (filtered p) := by
  intro i j k l hc
  exact ⟨hp i j k l hc,(passMod M i j k l hM).trans (nineValid i j k l hc)⟩

theorem reach180Nine : covers 180 (filtered at180) := keepNine (by decide) reach180
theorem reach1260Nine : covers 1260 (filtered at1260) := keepNine (by decide) reach1260
theorem reach2520Nine : covers 2520 (filtered at2520) := keepNine (by decide) reach2520
theorem reach7560Nine : covers 7560 (filtered at7560) := keepNine (by decide) reach7560

theorem propagateNine (M t : ℕ) (rs : List Filter) (P : Region)
    (hm : 180 ∣ M) :
    filtered (region M t rs P) = region M t rs (filtered P) := by
  funext a b c d
  simp only [filtered,region,passMod M a b c d hm,and_assoc,and_left_comm,and_comm]

def Residual : Prop := ∀ a b c d : ℕ, a < 7560 → b < 7560 → c < 7560 → d < 7560 →
    at7560 a b c d → pass9 a b c d = true →
    (a,b,c,d) ∉ listed → (a,b,c,d) ∉ tested → empty11 a b c d

theorem fromFiltered (e : Residual) : FrontCover := by
  let P : Region := fun a b c d => a < 7560 ∧ b < 7560 ∧ c < 7560 ∧ d < 7560 ∧ filtered at7560 a b c d
  have hp : covers 7560 P := fun i j k l hc =>
    ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
      Nat.mod_lt _ (by decide), reach7560Nine i j k l hc⟩
  have hs : ∀ a b c d, P a b c d → checkChildren 7560 11 a b c d pre11 dest = true := by
    rintro a b c d ⟨ha,hb,hc,hd,hat,h9⟩
    apply localBack
    intro hl
    by_cases ht : (a,b,c,d) ∈ tested
    · exact noChildren a b c d ht
    exact e a b c d ha hb hc hd hat h9 hl ht
  have ht := advance_sparse (M := 7560) (t := 11) dest (by decide) (by decide)
    (verified 83160 _ valid83160) hp hs
  intro i j k l hc
  simpa only [dest,List.contains_eq_mem,decide_eq_true_eq] using ht i j k l hc

theorem iffFiltered (e : Residual) (u : ℕ) (hu : 0 < u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17) :
    (∃ a : ℕ, numDerangements (3*u^2+1) = a^2) ↔ u = 1 :=
  iffFromFront (fromFiltered e) u hu hp

theorem primeFiltered (e : Residual) (u a : ℕ) (hu : 1 < u)
    (hs : numDerangements (3*u^2+1) = a^2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ 19 ≤ p :=
  primeFromFront (fromFiltered e) u a hu hs

end A000166.Quad.R15
