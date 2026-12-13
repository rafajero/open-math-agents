import FanPool20
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees Run
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
set_option maxHeartbeats 1500000 in
theorem advance (T : G.IsTournament) {k : ℕ} (bad : Blocked G k)
    (five : 5 ≤ k) (few : #{z | #(out G.Adj univ z) < k} ≤ k-3)
    (P : Finset V) (limit : 3*P.card < k+11)
    (big : 2*k+3 ≤ #(Common G.Adj univ P)+P.card) :
    ∃ Q : Finset V, Q.card=P.card+1 ∧ 2*k+3 ≤ #(Common G.Adj univ Q)+Q.card ∧
      2*#(Common G.Adj univ Q)+4 ≤ #(Common G.Adj univ P)+k+(2*P.card-5) := by
  let L := Common G.Adj univ P
  change 2*k+3 ≤ L.card+P.card at big
  let A := univ.filter fun z => #(out G.Adj univ z) < k
  let B := L.filter fun z => #(out G.Adj L z) < P.card-2
  change A.card ≤ k-3 at few
  have bc : B.card ≤ 2*P.card-5 := by
    by_cases h : 0 < P.card-2
    · have := FanReservoir.low_score_card_lt_on G.Adj T L h
      change B.card < 2*(P.card-2) at this
      omega
    simp [B,show P.card-2=0 by omega]
  let H := L \ (A ∪ B)
  have hc := le_card_sdiff (A ∪ B) L
  change L.card-(A ∪ B).card ≤ H.card at hc
  have ac := card_union_le A B
  have pos : 0<H.card := by omega
  obtain ⟨p,hp,min⟩ := exists_min_image H (fun p => (out G.Adj H p).card) (card_pos.mp pos)
  have t := sum_le_sum min
  rw [sum_const,smul_eq_mul] at t
  have small : 2*(out G.Adj H p).card + 1 ≤ H.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have z := Weighted.total G.Adj T H
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm H.card 2]
    omega
  obtain ⟨pl,no⟩ := mem_sdiff.mp hp
  have many : k ≤ #(out G.Adj univ p) := le_of_not_gt fun h =>
    no (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have gap : P.card-2 ≤ #(out G.Adj L p) := le_of_not_gt fun h =>
    no (mem_union_right _ (mem_filter.mpr ⟨pl,h⟩))
  have np : p ∉ P := fun e => T.1 p (dominates pl p e)
  refine ⟨insert p P,card_insert_of_notMem np,forceLarge T bad P p pl
    (show k+1 ≤ L.card by omega) many (show P.card ≤ #(out G.Adj L p)+2 by omega),?_⟩
  have eq : Common G.Adj univ (insert p P) = out G.Adj L p := by
    ext v
    simp only [Common,L,out,mem_filter,forall_mem_insert]
    tauto
  rw [eq]
  have split : out G.Adj L p ⊆ out G.Adj H p ∪ (L \ H) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    by_cases a : x ∈ H
    · exact mem_union_left _ (mem_filter.mpr ⟨a,v⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨u,a⟩)
  have := (card_le_card split).trans (card_union_le _ _)
  have sub := card_sdiff_add_card_eq_card (show H ⊆ L from sdiff_subset)
  change 2*#(out G.Adj L p)+4 ≤ L.card+k+(2*P.card-5)
  omega
#print axioms advance
end SumnerLowDegree.FanChain
