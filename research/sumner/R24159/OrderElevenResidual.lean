import OrderElevenSix
import Frontier58
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
namespace Sumner.Round59
def Remaining : Prop :=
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
        (¬ Sumner.Eight.Helpers.semi G (if n=11 then 5 else if n=10 then 4 else n-5)) → Embeds D G

theorem outer_H2_iff_remaining :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1.H2 ↔ Remaining := by
  refine ⟨?_,?_⟩
  · intro h n hn W _ _ D _ sz tr nh L hk cap hc V _ _ G _ host t conn irr B hb outside _
    exact h n hn D sz tr nh hk cap hc G host t conn irr hb outside
  · intro h
    apply Sumner.Round58.outer_H2_iff_remaining.mpr
    intro n hn W _ _ D _ sz tr nh L hk cap hc V _ _ G _ host t conn irr B hb outside low
    by_cases en : n=11
    · by_cases hs : semi G 5
      · have lf : L.card=5 ∨ L.card=6 := by omega
        rcases lf with five|six
        · exact Sumner.Round58.embeds11_five (sz.trans en) tr (by simpa [en] using host) t five hs
        · exact embeds11_six (sz.trans en) tr (by simpa [en] using host) t six hs
      · apply h n hn D sz tr nh hk cap hc G host t conn irr hb outside
        simpa only [if_pos en] using hs
    · apply h n hn D sz tr nh hk cap hc G host t conn irr hb outside
      change ¬semi G (if n=11 ∧ L.card=5 then 5 else if n=10 then 4 else n-5) at low
      simpa [en] using low
end Sumner.Round59
