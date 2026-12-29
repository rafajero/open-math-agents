import FormalConjectures.ErdosProblems.«743»

/-!
# Disjoint resources for a displaced third tripod

Rafael Jerônimo de Lima e Silva and OpenAI Codex.
Based on the Walecki block construction for the Gyárfás–Lehel problem.
These lemmas establish the selection and length accounting only.
-/
namespace E743.TripodResources

/-- One of seven disjoint options survives the two previously selected triples. -/
theorem seventh {α : Type*} [DecidableEq α] (P : Fin 7 → Finset α)
    (h : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (B C : Finset α) (hb : B.card ≤ 3) (hc : C.card ≤ 3) :
    ∃ i, Disjoint (P i) (B ∪ C) := by
  by_contra! bad
  have pick : ∀ i, ∃ x, x ∈ P i ∧ x ∈ B ∪ C := fun i =>
    Finset.not_disjoint_iff.mp (bad i)
  choose f hf using pick
  have fi : Function.Injective f := by
    intro i j e
    by_contra ne
    exact Finset.disjoint_left.mp (h i j ne) (hf i).1 (e.symm ▸ (hf j).1)
  have sub : Finset.univ.image f ⊆ B ∪ C := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hf i).2
  have n := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ fi, Finset.card_univ, Fintype.card_fin] at n
  have u := Finset.card_union_le B C
  omega

/-- A short cut and its complementary cut cannot collide with another pair. -/
theorem separate (m i j : ℕ) (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    Disjoint ({i, 2*m-1-i} : Finset ℕ) {j, 2*m-1-j} := by
  rw [Finset.disjoint_left]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem displaced (m d : ℕ) (hd : 2 < d) (hm : d < m) :
    (2*m-1-d)+2 = 2*m+1-d ∧ min d (2*m-1-d) = d ∧
    d ≠ 0 ∧ d ≠ 2 := by omega

theorem fee (j : ℕ) : j ∉ ({0,2,6} : Finset ℕ) ↔
    j = 1 ∨ (3 ≤ j ∧ j < 6) ∨ 7 ≤ j := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end E743.TripodResources
