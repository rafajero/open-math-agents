import LocalFork
import Repair
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)
namespace SumnerLowDegree.Sequence
open Triple Degrees Mixed Run Pivot
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

theorem universal {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ha : 2 ≤ A.card) (hi : A.card ≤ B.card+C.card) (ord : C.card ≤ B.card)
    (ratio : B.card ≤ 2*C.card+5) : Embeds D G := by
  classical
  let d := B.card+C.card
  have dc : B.card+C.card=d := rfl
  have pos := card_pos.mpr (show C.Nonempty from ⟨w,plan.right⟩)
  by_cases extra : B.card=7 ∧ C.card=1
  · exact chain (m:=15) ih pat tree host tour plan ha hi dc (Or.inr extra) ord ratio
      (Or.inl (by omega)) (singleFork ih pat tree tour plan ha extra.1 extra.2)
  have band : B.card ≤ 3*C.card+3 := by omega
  by_cases small : d ≤ 9
  · apply Mixed.embeds ih pat tree host tour plan
    unfold Budget width need
    omega
  by_cases large : 84 ≤ d
  · exact Directed.mixed ih pat tree host tour plan ha hi ord ratio (Or.inl large)
  let m := if d ≤ 22 then 2*d-2 else if d ≤ 50 then 2*d-3 else 2*d-4
  have sizes : (10 ≤ d ∧ d ≤ 22 ∧ m=2*d-2) ∨ (23 ≤ d ∧ d ≤ 50 ∧ m=2*d-3) ∨
      (51 ≤ d ∧ d ≤ 83 ∧ m=2*d-4) := by unfold m; split_ifs <;> omega
  exact chain ih pat tree host tour plan ha hi dc (by omega) ord ratio (Or.inr sizes)
    (localFork ih pat tree tour plan ha dc ord ratio band sizes)

theorem universalDual {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W}
    (plan : Layout (⟨fun x y => D.Adj y x⟩ : Digraph W) o u v w A B C)
    (ha : 2 ≤ A.card) (hi : A.card ≤ B.card+C.card) (ord : C.card ≤ B.card)
    (ratio : B.card ≤ 2*C.card+5) : Embeds D G := by
  classical
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  obtain ⟨T,ht,ho⟩ := tree
  have rev : IsOrientedTree Dr :=
    ⟨T,ht,⟨fun u v h => (ho.1 v u h).symm,fun u v h => ho.2 v u h.symm⟩⟩
  have gt : Gr.IsTournament := ⟨tour.1,fun x y ne => tour.2 y x (Ne.symm ne)⟩
  apply embeds_rev
  exact universal ih pat rev host gt plan ha hi ord ratio

theorem equal {n s : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W}
    (plan : Layout D o u v w A B C ∨ Layout (⟨fun x y => D.Adj y x⟩ : Digraph W) o u v w A B C)
    (ha : 2 ≤ A.card) (hi : A.card ≤ 2*s) (b : B.card=s) (c : C.card=s) : Embeds D G := by
  rcases plan with p|p
  · apply universal ih pat tree host tour p ha <;> omega
  apply universalDual ih pat tree host tour p ha <;> omega

#print axioms universal
#print axioms universalDual
#print axioms equal
end SumnerLowDegree.Sequence
