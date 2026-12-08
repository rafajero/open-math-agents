import Peel88

open Finset Sumner68

namespace Window301

variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

/-- At most `2*k + 1` vertices can have outdegree at most `k`. -/
theorem lowCount (T : Tour R) (S L : Finset V) (sub : L ⊆ S) (k : Nat)
    (low : ∀ v ∈ L, (out R S v).card ≤ k) : L.card ≤ 2*k + 1 := by
  by_contra! large
  obtain ⟨Q, subQ, sizeQ⟩ := Finset.le_card_iff_exists_subset_card.mp
    (show 2*(k+1) ≤ L.card by omega)
  obtain ⟨v, hv, high⟩ := Sumner70.highOut R Q T (k+1) sizeQ (by omega)
  have mono := Degree86.outMono R (subQ.trans sub) v
  have small := low v (subQ hv)
  omega

/-- In a tournament of positive even order `2*n`, each half-open interval
`[a, a+n)` with `a ≤ n` contains an outdegree. -/
theorem degreeWindow (T : Tour R) (S : Finset V) (n : Nat)
    (sz : S.card = 2*n) (pos : 0 < n) (a : Nat) (ha : a ≤ n) :
    ∃ v ∈ S, a ≤ (out R S v).card ∧ (out R S v).card < a+n := by
  by_cases zero : a = 0
  · obtain ⟨v, hv, hi⟩ := Sumner70.high R S T n sz pos
    have sp := Sumner68.split R T hv
    exact ⟨v, hv, by omega, by omega⟩
  by_cases last : a = n
  · obtain ⟨v, hv, hi⟩ := Sumner70.highOut R S T n sz pos
    have sp := Sumner68.split R T hv
    exact ⟨v, hv, by omega, by omega⟩
  by_contra! missed
  let L := S.filter (fun v => (out R S v).card < a)
  let H := S \ L
  have subL : L ⊆ S := filter_subset _ _
  have subH : H ⊆ S := sdiff_subset
  have left := lowCount R T S L subL (a-1) (by
    intro v hv
    have low : (out R S v).card < a := (mem_filter.mp hv).2
    omega)
  have right := lowCount (fun x y => R y x) (Peel88.reverseTour R T)
    S H subH (n-a-1) (by
      intro v hv
      obtain ⟨vs, notL⟩ := mem_sdiff.mp hv
      have ge : a ≤ (out R S v).card := Nat.le_of_not_gt
        (fun low => notL (mem_filter.mpr ⟨vs, low⟩))
      have high := missed v vs ge
      have sp := Sumner68.split R T vs
      change (inc R S v).card ≤ n-a-1
      omega)
  have count : H.card = S.card - L.card := card_sdiff_of_subset subL
  omega

/-- Select a vertex avoiding the bad list when a window of eleven scores is clear. -/
theorem select (T : Tour R) (S : Finset V) (sz : S.card = 22) (bad : List Nat)
    (a : Nat) (ha : a ≤ 11)
    (guard : bad.all (fun d => decide (d < a ∨ a+10 < d)) = true) :
    ∃ v ∈ S, (out R S v).card ∉ bad := by
  obtain ⟨v, hv, lower, upper⟩ := degreeWindow R T S 11 sz (by decide) a ha
  refine ⟨v, hv, ?_⟩
  intro badMem
  have outside := of_decide_eq_true (List.all_eq_true.mp guard _ badMem)
  omega

#print axioms lowCount
#print axioms degreeWindow
#print axioms select

end Window301
