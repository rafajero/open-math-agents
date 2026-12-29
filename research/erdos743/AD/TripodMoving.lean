import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# A moving forbidden pair in the three-tripod construction

Rafael Jerônimo de Lima e Silva and OpenAI Codex.
Resource and domain lemmas for the Walecki construction related to Gyárfás–Lehel.
A resource is a cycle or a length-pair index, with disjoint tags.
Geometric realizability and the certificate checks are external hypotheses.
-/
namespace E743.TripodMoving

/-- Eight disjoint options survive a single moving veto and two earlier choices. -/
theorem avoid {α : Type*} [DecidableEq α] (P : Fin 8 → Finset α)
    (h : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (d : α) (B C : Finset α) (hb : B.card ≤ 3) (hc : C.card ≤ 3) :
    ∃ i, Disjoint (P i) (insert d (B ∪ C)) := by
  by_contra! bad
  have pick : ∀ i, ∃ x, x ∈ P i ∧ x ∈ insert d (B ∪ C) := fun i =>
    Finset.not_disjoint_iff.mp (bad i)
  choose f hf using pick
  have fi : Function.Injective f := by
    intro i j e
    by_contra ne
    exact Finset.disjoint_left.mp (h i j ne) (hf i).1 (e.symm ▸ (hf j).1)
  have sub : Finset.univ.image f ⊆ insert d (B ∪ C) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hf i).2
  have n := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ fi, Finset.card_univ, Fintype.card_fin] at n
  have u := Finset.card_union_le B C
  have v := Finset.card_insert_le d (B ∪ C)
  omega

/-- The finite branch of the certificate has a uniform upper bound. -/
theorem finiteBound (n d : ℕ) (hd : 18 ≤ d) (hm : 2*d+2 ≤ n)
    (h : n < 216 ∨ n-d ≤ 186) : 38 ≤ n ∧ n ≤ 370 := by omega

/-- The eight base points used by the short-arm certificates. -/
def Base (D L : ℕ) : Prop :=
  ((D = 18 ∨ D = 20) ∧ (L = 124 ∨ L = 126)) ∨
  ((D = 62 ∨ D = 64) ∧ (L = 2*D+2 ∨ L = 2*D+4))

/-- Both moving indices use the very same parameter s at all three positions. -/
theorem cover (n d : ℕ) (hn : 216 ≤ n) (hd : 18 ≤ d) (hm : 2*d+2 ≤ n)
    (en : n % 2 = 0) (ed : d % 2 = 0) :
    ∃ D L s t : ℕ, Base D L ∧ d = D+4*s ∧ n = L+4*t+8*s := by
  have aux : ∃ D L : ℕ, Base D L ∧ D ≤ d ∧ (d-D)%4 = 0 ∧
      L + 2*(d-D) ≤ n ∧ (n-L)%4 = 0 := by
    by_cases small : d ≤ 60
    · refine ⟨if d%4 = 2 then 18 else 20, if n%4 = 0 then 124 else 126, ?_⟩
      unfold Base
      split <;> split <;> omega
    · refine ⟨if d%4 = 2 then 62 else 64, ?_⟩
      split
      · refine ⟨if n%4 = 2 then 126 else 128, ?_⟩
        unfold Base
        split <;> omega
      · refine ⟨if n%4 = 2 then 130 else 132, ?_⟩
        unfold Base
        split <;> omega
  obtain ⟨D, L, base, h₁, h₂, h₃, h₄⟩ := aux
  exact ⟨D, L, (d-D)/4, (n-L-2*(d-D))/4, base, by omega, by omega⟩

/-- In the symbolic branch no fixed arm profile can be a bounded leaf. -/
theorem unbounded (n d h : ℕ) (hn : 216 ≤ n) (ha : 186 < n-d)
    (hh : h = 0 ∨ h = 2 ∨ h = d) : 186 < n-h := by omega

end E743.TripodMoving
