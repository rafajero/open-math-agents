import ModerateStar
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
open private two_mul_sum_outDeg_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round49
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
theorem peel (t : G.IsTournament) (A : Finset V) (ha : A.Nonempty) :
    ∃ x∈A, 2*(A.filter (G.Adj x)).card < A.card := by
  classical
  by_contra! h
  have bound := sum_le_sum h
  rw [←mul_sum] at bound
  simp only [sum_const,nsmul_eq_mul] at bound
  have eq := two_mul_sum_outDeg_finset t A
  have pos := card_pos.mpr ha
  have lt := Nat.mul_lt_mul_of_pos_left (show A.card-1<A.card by omega) pos
  exact (Nat.not_le_of_gt lt) (bound.trans_eq eq)

theorem dominateNine (t : G.IsTournament) (H : Finset V) (sz : H.card=9) :
    ∃ R ⊆ H, R.card≤3 ∧ ∀ z∈H\R, ∃ r∈R, G.Adj z r := by
  classical
  obtain ⟨x,hx,dx⟩ := peel t H (card_pos.mp (by omega))
  let B := H.filter (G.Adj x)
  have bc : B.card≤4 := by dsimp [B]; omega
  by_cases hb : B.Nonempty
  · obtain ⟨y,hy,dy⟩ := peel t B hb
    let U := B.filter (G.Adj y)
    have uc : U.card≤1 := by dsimp [U]; omega
    let R := insert x (insert y U)
    refine ⟨R,?_,?_,?_⟩
    · exact insert_subset hx (insert_subset (mem_filter.mp hy).1 ((filter_subset _ _).trans (filter_subset _ _)))
    · have z := card_insert_le x (insert y U)
      have q := card_insert_le y U
      dsimp [R]; omega
    · intro z hz
      obtain ⟨zh,nR⟩ := mem_sdiff.mp hz
      simp only [R,mem_insert,not_or] at nR
      by_cases a : G.Adj x z
      · have hB : z∈B := mem_filter.mpr ⟨zh,a⟩
        have no : ¬G.Adj y z := fun h => nR.2.2 (mem_filter.mpr ⟨hB,h⟩)
        exact ⟨y,by simp [R],(t.2 z y nR.2.1).mpr no⟩
      · exact ⟨x,by simp [R],(t.2 z x nR.1).mpr a⟩
  · refine ⟨{x},singleton_subset_iff.mpr hx,by simp,?_⟩
    intro z hz
    obtain ⟨zh,ne⟩ := mem_sdiff.mp hz
    have zx : z≠x := by simpa using ne
    exact ⟨x,mem_singleton_self _,(t.2 _ _ zx).mpr (fun h => hb ⟨z,mem_filter.mpr ⟨zh,h⟩⟩)⟩
end Sumner.Round49
