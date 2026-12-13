import Apply22
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees TerminalFanGlue FanResidual AbsorbingPairs
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n k : ℕ} (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (exc : NoSinkAbsorption G D n)
include ih pat tree host tour exc
theorem pairBound (p : W) (fan : IsTerminalParent D p) (children : #(out D.Adj univ p) = k)
    (five : 5 ≤ k) (two : #(inc D.Adj univ p) = 2)
    {A B : Finset W} (parts : A ∪ B = pruned D p) (disj : Disjoint A B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (left : ∃ a ∈ A, D.Adj a p) (right : ∃ b ∈ B, D.Adj b p)
    (large : 2 ≤ A.card) (bpos : 2 ≤ B.card) (width : 2*B.card ≤ k+6) (bad : ¬ Embeds D G)
    (i : ℕ) (start : 5 ≤ i) (limit : 3*i ≤ k+19) :
    2^i*(k+22-3*i)+k ≤ n+96 := by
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
  have v := multiGap ih pat tree host tour exc p fan children five two.ge parts disj cross q hq
    unique large bpos width bad i start limit
  omega
#print axioms pairBound
theorem frontPair (hn : 7 ≤ n) (heart : ¬ Heart220.HasFourHeart D)
    (core : 5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (v : V) (degree : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G)
    (p : W) (fan : IsTerminalParent D p) (two : #(inc D.Adj univ p)=2) :
    let k := #(out D.Adj univ p)
    5 ≤ k ∧ ∃ A B : Finset W, A ∪ B = pruned D p ∧ Disjoint A B ∧
      (∃ a ∈ A, D.Adj a p) ∧ (∃ b ∈ B, D.Adj b p) ∧ B.card ≤ A.card ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x) ∧
      (B.card=1 ∨ k+6 < 2*B.card ∨ 677 ≤ n) ∧
      (2 ≤ B.card → 2*B.card ≤ k+6 →
      ∀ i : ℕ, 5 ≤ i → 3*i ≤ k+19 →
        2^i*(k+22-3*i)+k ≤ n+96) := by
  let k := #(out D.Adj univ p)
  obtain ⟨five,_,room,_⟩ :=
    (wide_constraints_of_nonembedding hn ih pat tree host tour heart exc core v degree bad).2 p fan
  change 5 ≤ k at five
  change 2*k+6+_ ≤ n at room
  obtain ⟨A,B,parts,disj,left,right,order,cross⟩ :=
    DoubleExtra.partition_with_predecessors tree p fan two.ge
  have count : A.card+B.card = n-k-1 := by
    rw [← card_union_of_disjoint disj, parts,pruned_card tree p,pat]
  have gap := pairBound ih pat tree host tour exc p fan (show #(out D.Adj univ p)=k from rfl)
    five two parts disj cross left right (by omega)
  refine ⟨five,A,B,parts,disj,left,right,order,cross,?_,fun b w => gap b w bad⟩
  obtain ⟨z,hz,_⟩ := right
  have pos := card_pos.mpr (show B.Nonempty from ⟨z,hz⟩)
  by_cases h : B.card=1
  · exact Or.inl h
  by_cases width : 2*B.card ≤ k+6
  · have a := gap (by omega) width bad 8 (by decide) (by omega)
    rw [show (2:ℕ)^8=256 by decide] at a
    exact Or.inr (Or.inr (by omega))
  exact Or.inr (Or.inl (by omega))
#print axioms frontPair
end SumnerLowDegree.FanChain
