import TwoSides
open Finset SimpleGraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)
namespace SumnerLowDegree.Front
open Degrees HallCut
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
  {T : SimpleGraph W} {n : ℕ}

theorem two_sides_source (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tr : T.IsTree) (ori : D.IsOrientation T)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (v : V) (degree : #(inc G.Adj univ v) ≤ 4)
    (r x z a b c : W) (xr : D.Adj r x) (rz : D.Adj z r)
    (aa : a ∈ side T x r) (bb : b ∈ side T z r) (bz : b ≠ z)
    (ca : c ∉ side T x r) (cb : c ∉ side T z r)
    (leaves : ∀ l ∈ ({a,b,c} : Finset W), l ∈ treeLeaves D ∧ ∀ w, ¬ D.Adj w l)
    (budget : max 1 (2*(side T x r).card-4) + max 1 (2*(side T z r).card-4) ≤ n) :
    Embeds D G := by
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  let _ : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  let _ : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  have rev : Dr.IsOrientation T :=
    ⟨fun u v h => (ori.1 v u h).symm,fun u v h => ori.2 v u h.symm⟩
  have eq (r : W) : (univ.filter (fun u => Dr.Adj r u ∨ Dr.Adj u r)) =
      univ.filter (fun u => D.Adj r u ∨ D.Adj u r) := by
    ext u
    simp [Dr, or_comm]
  have same : treeLeaves Dr = treeLeaves D := by
    ext l
    simp only [treeLeaves,mem_filter,eq]
  apply embeds_rev
  apply two_sides (G := Gr) hn ih pat tr rev host (Reversal.reverseTour G.Adj tour)
    v degree r x z a b c xr rz aa bb bz ca cb _ budget
  rw [same]
  exact leaves

#print axioms two_sides_source
end SumnerLowDegree.Front
