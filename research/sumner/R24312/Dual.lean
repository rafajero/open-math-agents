import Repair
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)
namespace SumnerLowDegree.Mixed
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

theorem dual {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W}
    (plan : Layout (⟨fun x y => D.Adj y x⟩ : Digraph W) o u v w A B C)
    (budget : Budget A.card B.card C.card) : Embeds D G := by
  classical
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  obtain ⟨T,ht,ho⟩ := tree
  have rev : IsOrientedTree Dr :=
    ⟨T,ht,⟨fun u v h => (ho.1 v u h).symm,fun u v h => ho.2 v u h.symm⟩⟩
  have gt : Gr.IsTournament := ⟨tour.1,fun x y ne => tour.2 y x (Ne.symm ne)⟩
  apply embeds_rev
  exact embeds ih pat rev host gt plan budget

theorem comparable {a b c : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (order : c ≤ b) :
    Budget a b c ↔ a ≤ b+5 ∧ max a b ≤ 2*c+5 := by
  unfold Budget width need
  omega

theorem equal (s : ℕ) (hs : 1 ≤ s) : Budget s s s := by
  unfold Budget width need
  omega

#print axioms comparable
#print axioms equal
#print axioms dual
end SumnerLowDegree.Mixed
