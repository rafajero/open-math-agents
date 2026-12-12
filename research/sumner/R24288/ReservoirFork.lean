import FanReservoir
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanReservoir
open Degrees
/-- Pick a center with enough successors and many high-score predecessors.
The second inequality credits victories inside the low candidates. -/
theorem fork_reservoir {V : Type} [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (tour : G.IsTournament)
    (R S : Finset V) (sub : S ⊆ R) {k h d : ℕ}
    (hp : 0 < h) (dp : 0 < d) (kd : k ≤ d)
    (many : 2*k+2*h ≤ S.card) (budget : 6*d+4*h ≤ 2*R.card+S.card+4) :
    ∃ z ∈ S, k ≤ #(out G.Adj R z) ∧
      h ≤ #(inc G.Adj (R.filter (fun x => d ≤ #(out G.Adj R x))) z) := by
  classical
  let H := R.filter (fun x => d ≤ #(out G.Adj R x))
  let A := S ∩ H
  have aH : A ⊆ H := inter_subset_right
  by_cases big : 2*h ≤ A.card
  · have small := low_score_card_lt_on (fun x y => G.Adj y x)
      (Reversal.reverseTour G.Adj tour) A hp
    obtain ⟨z,za,good⟩ : ∃ z ∈ A, h ≤ #(inc G.Adj A z) := by
      by_contra! bad
      have same : A.filter (fun z => #(out (fun x y => G.Adj y x) A z) < h) = A :=
        filter_eq_self.mpr bad
      rw [same] at small
      omega
    exact ⟨z,(mem_inter.mp za).1,kd.trans (mem_filter.mp (aH za)).2,
      good.trans (card_le_card (filter_subset_filter _ aH))⟩
  let B := S \ H
  have bR : B ⊆ R := sdiff_subset.trans sub
  have sz : B.card + A.card = S.card := by
    simp only [B,A,card_sdiff_add_card_inter]
  have bp : 0 < B.card := by omega
  let t := B.card / 2
  obtain ⟨z,zb,half⟩ : ∃ z ∈ B, t ≤ #(out G.Adj B z) := by
    by_cases tp : 0 < t
    · have small := low_score_card_lt_on G.Adj tour B tp
      by_contra! bad
      rw [filter_eq_self.mpr bad] at small
      unfold t at *
      omega
    obtain ⟨z,hz⟩ := card_pos.mp bp
    exact ⟨z,hz,by omega⟩
  have zH := (mem_sdiff.mp zb).2
  have zd : #(out G.Adj R z) < d :=
    lt_of_not_ge (fun he => zH (mem_filter.mpr ⟨bR zb,he⟩))
  have low := low_score_card_lt_on G.Adj tour R dp
  have total : H.card + #{x ∈ R | #(out G.Adj R x) < d} = R.card := by
    unfold H
    simp only [← not_le]
    rw [card_filter_add_card_filter_not]
  have dis : Disjoint (out G.Adj B z) (out G.Adj H z) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_filter.mp hy).1
  have union : out G.Adj B z ∪ out G.Adj H z ⊆ out G.Adj R z :=
    union_subset (filter_subset_filter _ bR) (filter_subset_filter _ (filter_subset _ _))
  have upper := card_le_card union
  rw [card_union_of_disjoint dis] at upper
  have cover : H ⊆ out G.Adj H z ∪ inc G.Adj H z := by
    intro y hy
    by_cases zy : G.Adj z y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,zy⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,(tour.2 y z (fun e => zH (e ▸ hy))).mpr zy⟩)
  have lower := (card_le_card cover).trans (card_union_le _ _)
  refine ⟨z,(mem_sdiff.mp zb).1,?_,?_⟩
  · unfold t at half
    omega
  · change h ≤ #(inc G.Adj H z)
    unfold t at half
    omega
#print axioms fork_reservoir
end SumnerLowDegree.FanReservoir
