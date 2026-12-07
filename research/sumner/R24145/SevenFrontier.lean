import SevenConclusion
import Conclusion
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
namespace Sumner.Repeated
def ResidualSeven : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, (Finset.univ.filter (fun z : W => D.Adj z x)).card = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A →
            (Finset.univ.filter (fun z : W => D.Adj y z)).card = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      let L := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      4 < L.card → n + 4 ≤ 3 * L.card → 5 ≤ n - L.card →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1 ∧
          (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2) →
        let B := Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1)
        L.card ≤ B.card →
        (∃ x : V, (Finset.univ.filter (fun u : V => G.Adj x u)).card + 4 < n ∨
          n + 1 < (Finset.univ.filter (fun u : V => G.Adj x u)).card) →
        (L.card ≤ 6 ∨ ¬ Sumner.Eight.Helpers.semi G (n-5)) → Embeds D G

theorem close_outer_H2_seven (h : ResidualSeven) :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1.H2 := by
  apply close_outer_H2_eight
  intro n hn W _ _ D _ hW tree noHeart L hk cap hc V _ _ G _ hV t strong irregular B hB outside residual
  by_cases k : L.card=7
  · by_cases sem : semi G (n-5)
    · exact embeds_all_seven hW tree hV t (by change 2≤n-L.card; omega) cap k sem
    · exact h n hn D hW tree noHeart hk cap hc G hV t strong irregular hB outside (Or.inr sem)
  · exact h n hn D hW tree noHeart hk cap hc G hV t strong irregular hB outside
      (residual.imp_left (fun small => by change L.card≤6; omega))
end Sumner.Repeated
