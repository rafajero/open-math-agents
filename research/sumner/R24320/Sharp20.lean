import Seed20
import FrontOneResidual
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees FanResidual AbsorbingPairs
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n k : ℕ} (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (exc : NoSinkAbsorption G D n)
include ih pat tree host tour exc

theorem degreeGap (p : W) (fan : IsTerminalParent D p) (children : #(out D.Adj univ p) = k)
    (one : #(inc D.Adj univ p) = 1) (five : 5 ≤ k) (room : k+3 ≤ n)
    (bad : ¬ Embeds D G) (i : ℕ) (start : 3 ≤ i) (limit : 3*i ≤ k+13) :
    ∀ x, k ≤ #(out G.Adj univ x) → 2^i*(k+16-3*i)+2*k ≤ 2*#(out G.Adj univ x)+32 := by
  intro x high
  apply gapScore tour x high (blocked ih pat tree host tour p fan children one room bad) five (by omega) _ i start limit
  have sink := TerminalFive.fan_card_le_sink_leaves fan
  have few := GreedyAbsorption.few_global_scores_le_succ host tour (by omega : 0 < k-2)
    (by omega) (by omega) exc
  have eq : (univ.filter fun x => #(out G.Adj univ x) < k) =
        (univ.filter fun x => #(out G.Adj univ x) ≤ k-2+1) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [eq]
  omega
#print axioms degreeGap

theorem orderGap (p : W) (fan : IsTerminalParent D p) (children : #(out D.Adj univ p) = k)
    (one : #(inc D.Adj univ p) = 1) (five : 5 ≤ k) (room : k+3 ≤ n)
    (core : 5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (bad : ¬ Embeds D G) (i : ℕ) (start : 3 ≤ i) (limit : 3*i ≤ k+13) :
    2^i*(k+16-3*i)+2*k ≤ 2*n+26 := by
  have count := single_predecessor_middle_band ih pat tree host tour p fan children one five
    (by omega) exc core bad
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < k+4) count)
  obtain ⟨_,lo,hi⟩ := mem_filter.mp hx
  have := degreeGap ih pat tree host tour exc p fan children one five room bad i start limit x (by omega)
  omega
#print axioms orderGap

theorem sharpResidual (hn : 7 ≤ n) (heart : ¬ Heart220.HasFourHeart D)
    (core : 5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (v : V) (degree : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G) :
    (∃ p, IsTerminalParent D p) ∧
    ∀ p, IsTerminalParent D p →
      let k := #(out D.Adj univ p)
      2 ≤ #(inc D.Adj univ p) ∨
      (88 ≤ n ∧ ∀ i : ℕ, 3 ≤ i → 3*i ≤ k+13 → 2^i*(k+16-3*i)+2*k ≤ 2*n+26) := by
  obtain ⟨ex,all⟩ := wide_constraints_of_nonembedding hn ih pat tree host tour heart exc core v degree bad
  refine ⟨ex,?_⟩
  intro p fan
  let k := #(out D.Adj univ p)
  obtain ⟨five,pos,large,_⟩ := all p fan
  change 5 ≤ k at five
  change 2*k+6+_ ≤ n at large
  by_cases h : 2 ≤ #(inc D.Adj univ p)
  · exact Or.inl h
  have g := orderGap ih pat tree host tour exc p fan (show #(out D.Adj univ p)=k from rfl)
    (by omega) five (by omega) core bad
  have b := g 5 (by decide) (by omega)
  rw [show (2:ℕ)^5=32 by decide] at b
  exact Or.inr ⟨by omega,g⟩
#print axioms sharpResidual
end SumnerLowDegree.FanChain
