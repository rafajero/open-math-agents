import RootSink
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Leaves
open Mixed Branches
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

theorem balancedCut {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (ord : C.card ≤ B.card)
    (ca : 2*A.card ≤ n) (cb : 2*B.card ≤ n)
    (forward : A.card ≤ C.card+7 ∨ ∃ r, Cut D o (insert o (A ∪ C)) r ∧ A.card ≤ C.card+7+2*r)
    (backward : B.card ≤ 5 ∨ ∃ s, Cut (⟨fun x y => D.Adj y x⟩ : Digraph W)
      o (insert o (B ∪ C)) s ∧ B.card ≤ 7+2*s) : Embeds D G := by
  have size : A.card+B.card+C.card=n-1 := by
    rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
      card_erase_of_mem (mem_univ _),card_univ,pat]
  apply tripleCut ih pat tree host tour plan ha hb ord
  · rcases forward with h|⟨r,cut,h⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨r,cut,by omega⟩
  rcases backward with h|⟨s,cut,h⟩
  · exact Or.inl (by omega)
  exact Or.inr ⟨s,cut,by omega⟩
#print axioms balancedCut

theorem paired {n r s : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (ord : C.card ≤ B.card)
    (fwd : Cut D o (insert o (A ∪ C)) r)
    (rev : Cut (⟨fun x y => D.Adj y x⟩ : Digraph W) o (insert o (B ∪ C)) s)
    (ra : A.card ≤ r+2) (sb : B.card ≤ s+2)
    (ba : B.card ≤ 2*A.card+2*C.card+4) (ab : A.card ≤ 2*B.card+C.card+4) : Embeds D G :=
  tripleCut ih pat tree host tour plan ha hb ord
    (Or.inr ⟨r,fwd,by omega⟩) (Or.inr ⟨s,rev,by omega⟩)
#print axioms paired
end SumnerLowDegree.Leaves
