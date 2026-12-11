import GreedyAbsorption
import SourceSuffices
import SingleCenterPacking

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.ArmCenter
open Degrees

/-- Sink absorption saves positions on the outgoing side. The two sets of
vertices missing their degree target are too small to cover the host. -/
theorem embeds_of_sink_budget
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (B C : Finset W) (z : W) (part : B ∪ C = univ.erase z) (dis : Disjoint B C)
    (cross : ∀ a ∈ B, ∀ b ∈ C, ¬ D.Adj a b ∧ ¬ D.Adj b a)
    (toCenter : ∀ a, D.Adj a z → a ∈ B) (fromCenter : ∀ a, D.Adj z a → a ∈ C)
    {i o j : ℕ} (ip : 0 < i) (jp : 0 < j) (jr : j+2 ≤ n)
    (leaves : j ≤ #{s | #{w | D.Adj w s} = 1 ∧ ∀ w, ¬ D.Adj s w})
    (outBudget : o ≤ j+2) (combined : 2*i+j+1 ≤ 2*n)
    (roomB : FanResidual.FitsAvailableRoom D B i)
    (roomC : FanResidual.FitsAvailableRoom D C o) : Embeds D G := by
  classical
  by_contra bad
  have exc := VirtualCut.no_absorption_of_failure ih pat tree host tour bad
  let L := univ.filter (fun x => #(out G.Adj univ x) ≤ j+1)
  let H := univ.filter (fun x => #(inc G.Adj univ x) < i)
  have low : L.card < j := GreedyAbsorption.few_global_scores_le_succ host tour jp jr leaves exc
  have high : H.card < 2*i := FanReservoir.low_score_card_lt_on _
    (Reversal.reverseTour G.Adj tour) univ ip
  have center : ∃ x : V, i ≤ #(inc G.Adj univ x) ∧ o ≤ #(out G.Adj univ x) := by
    by_contra! miss
    have cover : univ ⊆ L ∪ H := by
      intro x hx
      by_cases hi : i ≤ #(inc G.Adj univ x)
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,by have h := miss x hi; omega⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,lt_of_not_ge hi⟩)
    have count := (card_le_card cover).trans (card_union_le L H)
    rw [card_univ, host] at count
    omega
  obtain ⟨x, ins, outs⟩ := center
  have mono (A : Finset W) {s t : ℕ} (fits : FanResidual.FitsAvailableRoom D A s)
      (h : s ≤ t) : FanResidual.FitsAvailableRoom D A t := by
    intro R sub ne
    obtain ⟨T, tr, pos, cap, sep⟩ := fits R sub ne
    exact ⟨T, tr, pos, cap.trans h, sep⟩
  obtain ⟨f,fi⟩ := SingleCenterPacking.pack_at_center ih tree tour univ B C ⟨z,mem_univ z⟩
    part dis cross (fun a => toCenter a.val) (fun a => fromCenter a.val) (by simp [pat])
    univ x (mem_univ x) (mono B roomB ins) (mono C roomC outs)
  let g : D →g G := ⟨fun a => (f ⟨a,mem_univ a⟩).val,
    fun {a b} arc => f.map_adj' (u := ⟨a,mem_univ a⟩) (v := ⟨b,mem_univ b⟩) arc⟩
  exact bad ⟨g,fun _ _ eq => congrArg Subtype.val (fi (Subtype.ext eq))⟩

#print axioms embeds_of_sink_budget

end SumnerLowDegree.ArmCenter
