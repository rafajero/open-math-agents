import Wide
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Run
open Mixed
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V} {o u v w : W} {A B C : Finset W}

/-- The incoming side can occupy the entire other half. -/
theorem twinTree {n s : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    (plan : Layout D o u v w A B C) (b : B.card=s) (c : C.card=s)
    (lo : 2 ≤ A.card) (hi : A.card ≤ 2*s) (hs : 66 ≤ s) : Embeds D G := by
  apply seven (m:=(504*s-259)/127) (k:=30) ih pat tree host tour plan
  rw [b,c]
  exact twins lo hi hs

theorem wideTree {n : ℕ} (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    (plan : Layout D o u v w A B C)
    (lo : 2 ≤ A.card) (hi : A.card ≤ B.card+C.card)
    (ord : C.card ≤ B.card) (bal : B.card ≤ 2*C.card)
    (big : 148 ≤ B.card+C.card) : Embeds D G :=
  seven ih pat tree host tour plan (wide lo hi ord bal big)

#print axioms twinTree
#print axioms wideTree
end SumnerLowDegree.Run
