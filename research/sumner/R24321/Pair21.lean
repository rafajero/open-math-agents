import Chain21
import DoubleExtra
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees TerminalFanGlue FanResidual AbsorbingPairs
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n k : ℕ} (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (exc : NoSinkAbsorption G D n)
include ih pat tree host tour exc
set_option maxHeartbeats 1200000 in
theorem splitGap (p : W) (fan : IsTerminalParent D p) (children : #(out D.Adj univ p) = k)
    (five : 5 ≤ k) (two : 2 ≤ #(inc D.Adj univ p))
    {A B : Finset W} (parts : A ∪ B = pruned D p) (disj : Disjoint A B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (q : W) (hq : q ∈ A) (unique : ∀ a ∈ A, D.Adj a p → a = q)
    (large : 2 ≤ A.card) (bpos : 1 ≤ B.card)
    (bad : ¬ Embeds D G) (i : ℕ) (start : 3 ≤ i) (limit : 3*(i+fee B.card) ≤ k+13) :
    2^i*(k+16-3*(i+fee B.card))+2*k+4*fee B.card+2*#(inc D.Adj univ p) ≤ 2*n+28 := by
  have count : A.card+B.card = n-k-1 := by
    rw [← card_union_of_disjoint disj, parts,pruned_card tree p,pat,children]
  have m := many_medium_scores_of_nonembedding ih pat tree host tour p fan (k-5) (by omega)
    (by omega) exc bad
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < k-5+9) m)
  obtain ⟨_,lo,hi⟩ := mem_filter.mp hx
  have d := Degrees.split G.Adj tour (mem_univ x)
  rw [card_univ,host] at d
  have b : B.card ≤ k+4 := by
    by_contra! h
    have u : 5 ≤ 2*B.card-3 := by omega
    have a := Nat.mul_le_mul_left (2*B.card-3) (show 4 ≤ 2*B.card-3+1 by omega)
    unfold fee at limit
    dsimp only at limit
    omega
  have ban := transfer ih pat tree host tour p fan children parts disj cross q hq unique large bpos
    bad x (by omega)
  have sink := TerminalFive.fan_card_le_sink_leaves fan
  have few := GreedyAbsorption.few_global_scores_le_succ host tour (by omega : 0 < k-2)
    (by omega) (by omega) exc
  have eq : (univ.filter fun x => #(out G.Adj univ x) < k) =
        (univ.filter fun x => #(out G.Adj univ x) ≤ k-2+1) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [← eq] at few
  have res := gapScoreTight tour x (by omega : k ≤ #(out G.Adj univ x)) ban five
    (by omega) (by omega) (by omega) i start limit
  omega
#print axioms splitGap

theorem pairGap (p : W) (fan : IsTerminalParent D p) (children : #(out D.Adj univ p) = k)
    (five : 5 ≤ k) (two : #(inc D.Adj univ p) = 2)
    {A B : Finset W} (parts : A ∪ B = pruned D p) (disj : Disjoint A B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (left : ∃ a ∈ A, D.Adj a p) (right : ∃ b ∈ B, D.Adj b p)
    (large : 2 ≤ A.card) (bad : ¬ Embeds D G)
    (i : ℕ) (start : 3 ≤ i) (limit : 3*(i+fee B.card) ≤ k+13) :
    2^i*(k+16-3*(i+fee B.card))+2*k+4*fee B.card ≤ 2*n+24 := by
  obtain ⟨q,hq,qp⟩ := left
  obtain ⟨z,hz,zp⟩ := right
  have ne : q ≠ z := fun h => disjoint_left.mp disj hq (h.symm ▸ hz)
  have sub : ({q,z} : Finset W) ⊆ inc D.Adj univ p := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,qp⟩
    · exact mem_filter.mpr ⟨mem_univ _,zp⟩
  have eq := eq_of_subset_of_card_le sub (by simp [two,ne])
  have unique (a : W) (ha : a ∈ A) (arc : D.Adj a p) : a=q := by
    have m : a ∈ inc D.Adj univ p := mem_filter.mpr ⟨mem_univ _,arc⟩
    rw [← eq,mem_insert,mem_singleton] at m
    exact m.resolve_right (fun h => disjoint_left.mp disj ha (h.symm ▸ hz))
  have v := splitGap ih pat tree host tour exc p fan children five two.ge parts disj cross q hq
    unique large (card_pos.mpr ⟨z,hz⟩) bad i start limit
  omega
#print axioms pairGap
end SumnerLowDegree.FanChain
