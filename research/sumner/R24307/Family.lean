import Join
import ComponentPacking
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Bridge
open Degrees FanResidual
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]

theorem branches {n : ℕ} (hn : 2 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o z : W} {A B : Finset W} (plan : CutPlan D o z A B)
    (small : HasSmallPieces D A (B.card+2))
    (size : 5*(B.card+1) ≤ n-1) : Embeds D G := by
  have count : A.card+B.card=n-2 := by
    rw [← card_union_of_disjoint plan.dis,plan.part,
      card_erase_of_mem (mem_erase.mpr ⟨plan.diff.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,pat]
    omega
  apply embeds_fifth hn ih pat tree host tour plan _ size
  intro S sub pos
  obtain ⟨C,u,v,w,l⟩ := small S sub pos
  have := card_le_card sub
  exact ⟨C,u,v,by omega,l⟩

theorem previous_family (q : ℕ) (hq : 26 ≤ q) :
    let b := 8+2+2*(9+q)
    let n := 1+5*b+(23+2+2*(1+5))+(1+2+2*(4+30))
    5*b ≤ n-1 ∧ 37 ≤ b+1 ∧ 71 ≤ b+1 ∧ n=10*q+249 := by
  dsimp
  omega

#print axioms branches
#print axioms previous_family
end SumnerLowDegree.Bridge
