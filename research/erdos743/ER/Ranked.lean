import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
# Prescribed cuts after reserving exceptional rows

Rafael Jerônimo de Lima e Silva with OpenAI Codex, December 2026.
ER04 extends the nested lists of AD39. Feasible cuts are supplied by geometry.
-/

namespace E743.ER04

open Finset

/-- Spent rows in an initial segment miss at least one label there. -/
theorem prefixLoss (spent : Finset ℕ) (rank : ℕ → ℕ) (K : ℕ)
    (large : ∀ i ∈ spent, i ≤ rank i)
    (witness : ∃ i ∈ spent, i ≤ K ∧ K < rank i) :
    (spent.filter fun i => rank i ≤ K).card + 1 ≤
      (spent.filter fun i => i ≤ K).card := by
  obtain ⟨w, hw, hle, hgt⟩ := witness
  have h : insert w (spent.filter fun i => rank i ≤ K) ⊆
      spent.filter fun i => i ≤ K := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_filter.mpr ⟨hw, hle⟩
    · obtain ⟨ha, hb⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨ha, (large i ha).trans hb⟩
  have b := card_le_card h
  rw [card_insert_of_notMem (by simp [hgt.not_ge])] at b
  exact b

/-- One additional label at the last rank compensates for zero. -/
theorem bridge (spent : Finset ℕ) (rank : ℕ → ℕ) (a h K : ℕ)
    (zero : 0 ∈ spent) (aux : a ∈ spent)
    (start : a ≤ rank 0) (last : rank a = h) (lt : K < h)
    (large : ∀ i ∈ spent, i ≤ rank i) :
    K + 1 - (spent.filter fun i => i ≤ K).card ≤
      K - (spent.filter fun i => rank i ≤ K).card := by
  have witness : ∃ i ∈ spent, i ≤ K ∧ K < rank i := by
    by_cases p : K < a
    · exact ⟨0, zero, Nat.zero_le _, p.trans_le start⟩
    · exact ⟨a, aux, by omega, by omega⟩
  have := prefixLoss spent rank K large witness
  omega

/-- Match all intact pairs by the initial segment inequalities. -/
theorem rankedCuts {I V : Type*} [Fintype I] [Fintype V]
    (key : I → ℕ) (rank : V → ℕ) (equal : Fintype.card I = Fintype.card V)
    (initialBound : ∀ i, (univ.filter fun j => key j ≤ key i).card ≤
      (univ.filter fun r => rank r ≤ key i).card) :
    ∃ f : I → V, Function.Bijective f ∧ ∀ i, rank (f i) ≤ key i := by
  classical
  let A (i : I) := univ.filter fun r => rank r ≤ key i
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion A).card := by
    intro S
    by_cases ne : S.Nonempty
    · obtain ⟨i, hi, hm⟩ := S.exists_max_image key ne
      have sub : S ⊆ univ.filter fun j => key j ≤ key i :=
        fun j hj => mem_filter.mpr ⟨mem_univ j, hm j hj⟩
      have into : A i ⊆ S.biUnion A :=
        fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩
      exact (card_le_card sub).trans ((initialBound i).trans (card_le_card into))
    · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨f, hf, hA⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, equal⟩,
    fun i => (mem_filter.mp (hA i)).2⟩

/-- A common successful partition allows simultaneous certificates. -/
theorem masks {T I P C : Type*} (ok : P → I → T → C → Prop)
    (compatible : C → C → Prop)
    (disjoint : ∀ p i j t u a b, i ≠ j → ok p i t a → ok p j u b → compatible a b)
    (covers : ∀ f : I → T, ∃ p, ∀ i, ∃ c, ok p i (f i) c) (f : I → T) :
    ∃ p, ∃ g : I → C, (∀ i, ok p i (f i) (g i)) ∧
      ∀ i j, i ≠ j → compatible (g i) (g j) := by
  obtain ⟨p, h⟩ := covers f
  choose g hg using h
  exact ⟨p, g, hg, fun i j ne => disjoint p i j _ _ _ _ ne (hg i) (hg j)⟩

end E743.ER04
