import Ninth
import Reach19
import Exact
import Merge

namespace A000166.Quad.R19
open QuadLift R13 R14 R15 R16 R17 R18

def remaining19 (a b c d : ℕ) :=
    remaining18 a b c d ∧ ¬ multiples9 a b c d ∧
    (a%36,b%36,c%36,d%36) ≠ (16,32,28,4) ∧
    (a,b,c,d) ∉ parents setsExact ∧ (a,b,c,d) ∉ parents setsMerge

theorem reach19 : covers 7560 remaining19 := by
  intro i j k l hc
  refine ⟨reach18 _ _ _ _ hc, ?_, ?_, noParent _ _ validExact _ _ _ _ hc,
    noParent _ _ validMerge _ _ _ _ hc⟩
  · simp only [multiples9,Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 7560)]
    exact not9 _ _ _ _ hc
  · simp only [Nat.mod_mod_of_dvd _ (by decide : 36 ∣ 7560)]
    exact root_cut _ _ _ _ hc

theorem square_iff_enlarged (u : ℕ) (hu : 0 < u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17)
    (h : ¬ remaining19 (u.factorization 5 % 7560) (u.factorization 7 % 7560)
      (u.factorization 13 % 7560) (u.factorization 17 % 7560)) :
    (∃ a : ℕ, numDerangements (3 * u ^ 2 + 1) = a ^ 2) ↔ u = 1 := by
  constructor
  · rintro ⟨a,hs⟩
    by_contra ne
    have hf := factor17 u a (by omega) hs (fun p hq hd => by have := hp p hq hd; omega)
    have ht : 1 < product17 u := by omega
    have he : numDerangements (3 * (product17 u)^2 + 1) = a^2 := by rw [← hf,hs]
    unfold product17 at ht he
    exact h (reach19 _ _ _ _ (candidate17 _ _ _ _ a ht he))
  · rintro rfl
    exact ⟨3,by decide⟩

def Rest19 := ∀ a b c d : ℕ, a < 7560 → b < 7560 → c < 7560 → d < 7560 →
    remaining19 a b c d → (a,b,c,d) ∉ listed → (a,b,c,d) ∉ tested → (a,b,c,d) ∉ extra →
    outcome a b c d

theorem finish19 (h : Rest19) : FrontCover := by
  intro i j k l hc
  have h0 := h _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (reach19 i j k l hc)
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

theorem iff_if_rest19 (h : Rest19) (u : ℕ) (hu : 0 < u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17) :
    (∃ a : ℕ, numDerangements (3 * u ^ 2 + 1) = a ^ 2) ↔ u = 1 :=
  iffFromFront (finish19 h) u hu hp

theorem prime_if_rest19 (h : Rest19) (u a : ℕ) (hu : 1 < u)
    (hs : numDerangements (3 * u ^ 2 + 1) = a ^ 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ 19 ≤ p :=
  primeFromFront (finish19 h) u a hu hs

end A000166.Quad.R19
