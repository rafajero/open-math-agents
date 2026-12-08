import GlueCut211Result
open Finset
namespace SumnerCutResidual
def IsOrientedTree{W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T

def Embeds{W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (D' : Digraph V) : Prop :=
  ∃ f : D →g D', Function.Injective f

def Target : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj w z}) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj z w}) →
        Embeds D G

def Large : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj w z}) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj z w}) →
        (¬ (∃ v, (Sumner68.inc G.Adj univ v).card ≤ 2 ∨ (Sumner68.out G.Adj univ v).card ≤ 2)) → Embeds D G

def Occupied : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj w z}) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj z w}) →
        (∃ v, (Sumner68.inc G.Adj univ v).card ≤ 2 ∨ (Sumner68.out G.Adj univ v).card ≤ 2) → (∀ a, 2 ≤ a → a ≤ n-1 → ∃ v, a ≤ (Sumner68.out G.Adj univ v).card ∧ (Sumner68.out G.Adj univ v).card < a+(n-3)) → Embeds D G

theorem residuals_suffice (large : Large) (occupied : Occupied) : Target := by
  classical
  intro n hn ih W _ _ D _ pat tree heart leaves bound core V _ _ G _ host tour strong score sinks sources
  by_cases low : (∃ v, (Sumner68.inc G.Adj univ v).card ≤ 2 ∨ (Sumner68.out G.Adj univ v).card ≤ 2)
  · by_cases filled : (∀ a, 2 ≤ a → a ≤ n-1 → ∃ v, a ≤ (Sumner68.out G.Adj univ v).card ∧ (Sumner68.out G.Adj univ v).card < a+(n-3))
    · exact occupied n hn ih D pat tree heart leaves bound core G host tour strong score sinks sources low filled
    · push_neg at filled
      obtain ⟨a, start, stop, gap⟩ := filled
      apply GlueCut211.official_gap_of_smaller G D (by omega) ih pat tree tour host strong start stop _ low
      rintro ⟨v, l, h⟩
      exact (not_lt_of_ge (gap v l)) h
  · exact large n hn ih D pat tree heart leaves bound core G host tour strong score sinks sources low

#print axioms residuals_suffice
end SumnerCutResidual
