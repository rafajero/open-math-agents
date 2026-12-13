import Power22
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees Run TerminalFanGlue FanResidual AbsorbingPairs
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n k : ℕ} (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (exc : NoSinkAbsorption G D n)
include ih pat tree host tour exc
set_option maxHeartbeats 1800000 in
theorem multiGap (p : W) (fan : IsTerminalParent D p) (children : #(out D.Adj univ p) = k)
    (five : 5 ≤ k) (two : 2 ≤ #(inc D.Adj univ p))
    {A B : Finset W} (parts : A ∪ B = pruned D p) (disj : Disjoint A B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (q : W) (hq : q ∈ A) (unique : ∀ a ∈ A, D.Adj a p → a = q)
    (large : 2 ≤ A.card) (bpos : 2 ≤ B.card) (width : 2*B.card ≤ k+6)
    (bad : ¬ Embeds D G) (i : ℕ) (start : 5 ≤ i) (limit : 3*i ≤ k+19) :
    2^i*(k+22-3*i)+k+#(inc D.Adj univ p) ≤ n+98 := by
  let m := 2*B.card-2
  have count : A.card+B.card = n-k-1 := by
    rw [← card_union_of_disjoint disj, parts,pruned_card tree p,pat,children]
  have med := many_medium_scores_of_nonembedding ih pat tree host tour p fan (k-5) (by omega)
    (by omega) exc bad
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq
    ((show m ≤ k-5+9 by unfold m; omega).trans med)
  have safe (c : V) (hc : c ∈ S) : k ≤ #(out G.Adj univ c) ∧
      A.card+m ≤ #(inc G.Adj univ c) := by
    obtain ⟨_,lo,hi⟩ := mem_filter.mp (sub hc)
    have d := Degrees.split G.Adj tour (mem_univ c)
    rw [card_univ,host] at d
    unfold m
    omega
  have trap : Trapped G k m A.card := by
    intro Z size
    have e : m = max 1 (2*B.card-2) := by unfold m; omega
    rw [e]
    exact deferPart ih pat tree host tour p fan children parts disj cross q hq unique large
      (by omega) bad Z (by unfold m at size;omega)
  have sink := TerminalFive.fan_card_le_sink_leaves fan
  have few := GreedyAbsorption.few_global_scores_le_succ host tour (by omega : 0 < k-2)
    (by omega) (by omega) exc
  have eq : (univ.filter fun x => #(out G.Adj univ x) < k) =
        (univ.filter fun x => #(out G.Adj univ x) ≤ k-2+1) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [← eq] at few
  have res := commonGap tour trap five (by omega) (by unfold m; omega) S sz safe i start limit
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by unfold m at sz; omega)
  obtain ⟨_,_,hi⟩ := mem_filter.mp (sub hx)
  have bound : Common G.Adj univ S ⊆ out G.Adj univ x := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,dominates hz x hx⟩
  have := card_le_card bound
  omega
#print axioms multiGap
end SumnerLowDegree.FanChain
