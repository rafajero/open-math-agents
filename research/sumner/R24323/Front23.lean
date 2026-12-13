import Split23
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees TerminalFanGlue FanResidual AbsorbingPairs
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n k : ℕ} (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (exc : NoSinkAbsorption G D n)
include ih pat tree host tour exc
theorem pair23 (p : W) (fan : IsTerminalParent D p) (children : #(out D.Adj univ p) = k)
    (five : 5 ≤ k) (two : #(inc D.Adj univ p) = 2)
    {A B : Finset W} (parts : A ∪ B = pruned D p) (disj : Disjoint A B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (left : ∃ a ∈ A, D.Adj a p) (right : ∃ b ∈ B, D.Adj b p)
    (large : 2 ≤ A.card) (bpos : 2 ≤ B.card) (width : B.card ≤ k+4)
    (pay : fee23 (2*B.card-2-#(Mid23 G n k)) ≤ k+4) (bad : ¬ Embeds D G) :
    Alternative n k (2*B.card-2) #(Mid23 G n k) := by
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
  exact split23 ih pat tree host tour exc p fan children five two.ge parts disj cross q hq
    unique large bpos width pay bad
#print axioms pair23
omit ih pat tree host tour exc in
theorem smallFee {d : ℕ} (h : d ≤ 3) : fee23 d ≤ 3 := by
  have m := Nat.mul_le_mul_left d (show d+1 ≤ 4 by omega)
  unfold fee23
  omega
#print axioms smallFee

theorem front23 (hn : 7 ≤ n) (heart : ¬ Heart220.HasFourHeart D)
    (core : 5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (v : V) (degree : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G)
    (p : W) (fan : IsTerminalParent D p) (two : #(inc D.Adj univ p)=2) :
    let k := #(out D.Adj univ p)
    5 ≤ k ∧ ∃ A B : Finset W, A ∪ B = pruned D p ∧ Disjoint A B ∧
      (∃ a ∈ A, D.Adj a p) ∧ (∃ b ∈ B, D.Adj b p) ∧ B.card ≤ A.card ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x) ∧
      k+4 ≤ #(Mid23 G n k) ∧
      (B.card=1 ∨ k+9 < 2*B.card ∨ 677 ≤ n) ∧
      (2 ≤ B.card → B.card ≤ k+4 → fee23 (2*B.card-2-#(Mid23 G n k)) ≤ k+4 →
        Alternative n k (2*B.card-2) #(Mid23 G n k)) := by
  let k := #(out D.Adj univ p)
  obtain ⟨five,_,room,_⟩ :=
    (wide_constraints_of_nonembedding hn ih pat tree host tour heart exc core v degree bad).2 p fan
  change 5 ≤ k at five
  change 2*k+6+_ ≤ n at room
  obtain ⟨A,B,parts,disj,left,right,order,cross⟩ :=
    DoubleExtra.partition_with_predecessors tree p fan two.ge
  have count : A.card+B.card = n-k-1 := by
    rw [← card_union_of_disjoint disj, parts,pruned_card tree p,pat]
  have gap := pair23 ih pat tree host tour exc p fan (show #(out D.Adj univ p)=k from rfl)
    five two parts disj cross left right (by omega)
  have med := many_medium_scores_of_nonembedding ih pat tree host tour p fan (k-5)
    (show #(out D.Adj univ p)=k-5+5 by change k=_;omega) (by omega) exc bad
  have ms : k+4 ≤ #(Mid23 G n k) := by
    refine (show k+4 ≤ k-5+9 by omega).trans (med.trans (card_le_card ?_))
    intro c hc
    obtain ⟨u,l,h⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨u,by omega,by omega⟩
  refine ⟨five,A,B,parts,disj,left,right,order,cross,ms,?_,fun b w h => gap b w h bad⟩
  obtain ⟨z,hz,_⟩ := right
  have pos := card_pos.mpr (show B.Nonempty from ⟨z,hz⟩)
  by_cases h : B.card=1
  · exact Or.inl h
  by_cases width : 2*B.card ≤ k+9
  · have cost := smallFee (show 2*B.card-2-#(Mid23 G n k) ≤ 3 by omega)
    right
    right
    rcases gap (by omega) (by omega) (by omega) bad with ⟨_,all⟩|⟨_,short⟩
    · have a := all 8 (by decide) (by omega)
      rw [show (2:ℕ)^8=256 by decide] at a
      omega
    have big : 1024 ≤ (2:ℕ)^(k+8-fee23 (2*B.card-2-#(Mid23 G n k))) := by
      rw [show (1024:ℕ)=2^10 by decide]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact Or.inr (Or.inl (by omega))
#print axioms front23
end SumnerLowDegree.FanChain
