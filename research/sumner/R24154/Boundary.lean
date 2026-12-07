import Split
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49
open private highExists from SelectCore
open private degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round54
/-- A certificate may cover either both extreme outdegrees or the four large ones. -/
theorem boundaryPivot {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (m : ℕ) (host : Fintype.card V=2*(m+5)-2) (t : G.IsTournament)
    (lower : semi G m) (exactMin : ¬ semi G (m+1)) (Accept : ℕ → Prop)
    (cover : (Accept m ∧ Accept (m+7)) ∨ (∀ d, m+4≤d → d≤m+7 → Accept d)) :
    ∃ x : V, Accept (degreeS G true x) := by
  classical
  have total (x : V) : degreeS G true x + degreeS G false x=2*m+7 := by
    have h := degree_sum_finset t univ x (mem_univ _)
    rw [card_univ,host] at h
    change degreeS G true x + degreeS G false x = _ at h
    omega
  rcases cover with ends|high
  · by_contra! none
    apply exactMin
    intro x
    have a := lower x
    change m≤degreeS G true x ∧ m≤degreeS G false x at a
    have d := total x
    have ne : degreeS G true x≠m := fun e => none x (e ▸ ends.1)
    have ne' : degreeS G true x≠m+7 := fun e => none x (e ▸ ends.2)
    change m+1≤degreeS G true x ∧ m+1≤degreeS G false x
    omega
  · obtain ⟨x,d⟩ := highExists (by omega) host t true
    have h := (lower x).2
    change m≤degreeS G false x at h
    change m+5-1≤degreeS G true x at d
    have q := total x
    exact ⟨x,high _ (by omega) (by omega)⟩
end Sumner.Round54
