import Merge
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_rev)
namespace SumnerLowDegree.Front
open Degrees HallCut
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

/-- Source-leaf version of all_lengths, for either side of the semidegree cut. -/
theorem all_lengths_source (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (heart : ¬ Heart220.HasFourHeart D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (v : V) (low : #(out G.Adj univ v) ≤ 4 ∨ #(inc G.Adj univ v) ≤ 4)
    (pure : ∀ l ∈ treeLeaves D, ∀ w, ¬ D.Adj w l)
    (centers : ∀ r, 3 ≤ #(univ.filter (fun u => D.Adj r u ∨ D.Adj u r)) →
      ∃ c ∈ treeLeaves D, D.Adj c r) :
    Embeds D G := by
  let Dr : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Gr : Digraph V := ⟨fun x y => G.Adj y x⟩
  let _ : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  let _ : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  obtain ⟨T, ht, ho⟩ := tree
  have rev : IsOrientedTree Dr :=
    ⟨T,ht,⟨fun u v h => (ho.1 v u h).symm,fun u v h => ho.2 v u h.symm⟩⟩
  have no : ¬ Heart220.HasFourHeart Dr := fun hr => heart (Heart220.hasFourHeart_reversal Dr hr)
  have eq (r : W) : (univ.filter (fun u => Dr.Adj r u ∨ Dr.Adj u r)) =
      univ.filter (fun u => D.Adj r u ∨ D.Adj u r) := by
    ext u
    simp [Dr, or_comm]
  have same : treeLeaves Dr = treeLeaves D := by
    ext l
    simp only [treeLeaves,mem_filter,eq]
  apply embeds_rev
  apply all_lengths (G := Gr) hn ih pat rev no host (Reversal.reverseTour G.Adj tour) v low.symm
  · rw [same]; exact pure
  · intro r h
    rw [eq] at h
    rw [same]
    exact centers r h

#print axioms all_lengths_source
end SumnerLowDegree.Front
