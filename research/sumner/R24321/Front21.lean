import Pair21
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees TerminalFanGlue FanResidual AbsorbingPairs
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n k : ℕ} (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (exc : NoSinkAbsorption G D n)
include ih pat tree host tour exc

theorem residualPair (hn : 7 ≤ n) (heart : ¬ Heart220.HasFourHeart D)
    (core : 5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (v : V) (degree : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G)
    (p : W) (fan : IsTerminalParent D p) (two : #(inc D.Adj univ p)=2) :
    let k := #(out D.Adj univ p)
    5 ≤ k ∧ ∃ A B : Finset W, A ∪ B = pruned D p ∧ Disjoint A B ∧
      (∃ a ∈ A, D.Adj a p) ∧ (∃ b ∈ B, D.Adj b p) ∧ B.card ≤ A.card ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x) ∧
      (4 ≤ B.card ∨ 89 ≤ n) ∧
      ∀ i : ℕ, 3 ≤ i → 3*(i+fee B.card) ≤ k+13 →
        2^i*(k+16-3*(i+fee B.card))+2*k+4*fee B.card ≤ 2*n+24 := by
  let k := #(out D.Adj univ p)
  obtain ⟨five,_,room,_⟩ :=
    (wide_constraints_of_nonembedding hn ih pat tree host tour heart exc core v degree bad).2 p fan
  change 5 ≤ k at five
  change 2*k+6+_ ≤ n at room
  obtain ⟨A,B,parts,disj,left,right,order,cross⟩ :=
    DoubleExtra.partition_with_predecessors tree p fan two.ge
  have count : A.card+B.card = n-k-1 := by
    rw [← card_union_of_disjoint disj, parts,pruned_card tree p,pat]
  have gap := pairGap ih pat tree host tour exc p fan (show #(out D.Adj univ p)=k from rfl)
    five two parts disj cross left right (by omega) bad
  refine ⟨five,A,B,parts,disj,left,right,order,cross,?_,gap⟩
  by_cases h : 4 ≤ B.card
  · exact Or.inl h
  have zero : fee B.card = 0 := by
    have cases : B.card=0 ∨ B.card=1 ∨ B.card=2 ∨ B.card=3 := by omega
    rcases cases with e|e|e|e <;> rw [e] <;> decide
  have a := gap 5 (by decide) (by omega)
  rw [zero,show (2:ℕ)^5=32 by decide] at a
  exact Or.inr (by omega)
#print axioms residualPair
end SumnerLowDegree.FanChain
