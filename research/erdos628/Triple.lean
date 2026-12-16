import Blocks
import NoCover
/- Erdős 628 P39. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Triple
open Finset E628.Block E628.UniformCut
variable {V : Type} [DecidableEq V] {Q S A B C : Finset V} {F : V → Finset V} {x y : V}

theorem twice (A B C : Finset V) :
    2 * (A ∪ B ∪ C).card ≤ (A ∪ B).card + (A ∪ C).card + (B ∪ C).card := by
  have a := card_union_add_card_inter (A ∪ B) (A ∪ C)
  rw [show A ∪ B ∪ (A ∪ C) = A ∪ B ∪ C by ext; simp only [mem_union]; tauto] at a
  have b := card_le_card (show A ⊆ (A ∪ B) ∩ (A ∪ C) from fun _ h =>
    mem_inter.mpr ⟨mem_union_left _ h,mem_union_left _ h⟩)
  have c := card_union_le A (B ∪ C)
  rw [← union_assoc] at c
  omega

theorem reserved (four : Q.card = 4)
    (pairs : ∀ i ∈ Q, ∀ j ∈ Q, (F i ∪ F j).card + 5 ≤ S.card)
    (xq : x ∈ Q) : 15 ≤ S.card + 2 * (S \ (Q.erase x).biUnion F).card := by
  have three : (Q.erase x).card = 3 := by rw [card_erase_of_mem xq,four]
  obtain ⟨i,j,k,_,_,_,e⟩ := card_eq_three.mp three
  have sub : ({i,j,k} : Finset V) ⊆ Q := e ▸ erase_subset x Q
  have iq := sub (by simp : i ∈ ({i,j,k} : Finset V))
  have jq := sub (by simp : j ∈ ({i,j,k} : Finset V))
  have kq := sub (by simp : k ∈ ({i,j,k} : Finset V))
  have a := pairs i iq j jq
  have b := pairs i iq k kq
  have c := pairs j jq k kq
  have d := twice (F i) (F j) (F k)
  rw [e]
  simp only [biUnion_insert,singleton_biUnion,← union_assoc]
  rw [card_sdiff,inter_comm]
  have t := card_le_card (inter_subset_right (s₁:=S) (s₂:=F i ∪ F j ∪ F k))
  omega

theorem different (four : Q.card = 4) (cover : S ⊆ Q.biUnion F)
    (pairs : ∀ i ∈ Q, ∀ j ∈ Q, (F i ∪ F j).card + 5 ≤ S.card)
    (small : S.card ≤ 14) (xq : x ∈ Q) (yq : y ∈ Q) (ne : x ≠ y) :
    ¬ F x ⊆ F y := by
  have n := reserved four pairs xq
  obtain ⟨s,h⟩ := card_pos.mp (show 0 < (S \ (Q.erase x).biUnion F).card by omega)
  obtain ⟨ss,miss⟩ := mem_sdiff.mp h
  obtain ⟨z,zq,hz⟩ := mem_biUnion.mp (cover ss)
  intro sub
  by_cases e : z = x
  · exact miss (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨ne.symm,yq⟩,sub (e ▸ hz)⟩)
  exact miss (mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨e,zq⟩,hz⟩)

#print axioms twice
#print axioms reserved
#print axioms different

variable [Fintype V] (G : SimpleGraph V) {W : Finset V} {v : V}
theorem exclusion (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (vw : v ∈ W) (eq : S = nb G W v) (small : S.card ≤ 14)
    (sub : Q ⊆ (W \ {v}) \ S) (cl : G.IsClique (Q : Set V)) (four : Q.card = 4)
    (touch : ∀ x ∈ Q, ∃ s ∈ S, G.Adj x s) :
    ∀ t ∈ ((W \ {v}) \ S) \ Q, ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j →
       ¬ holes G S t ⊆ holes G S i ∪ holes G S j := by
  obtain ⟨cov,_,pairs⟩ := Blocks.bounds G rank ns cap vw eq small sub cl four touch
  have st := Degree.stableBelow G rank ns cap vw (by rw [← eq]; omega)
  rw [← eq] at st
  intro t ht i hi j hj ne
  obtain ⟨a,b⟩ := mem_sdiff.mp ht
  have qw := (sub.trans sdiff_subset).trans sdiff_subset
  exact NoCover.escapePair G rank ns vw eq st (qw hi) (qw hj) (cl hi hj ne)
    (different four cov pairs small hi hj ne) (different four cov pairs small hj hi ne.symm)
    (mem_sdiff.mp a).1 (mem_sdiff.mp a).2 (fun e => b (e ▸ hi)) (fun e => b (e ▸ hj))
#print axioms exclusion
end E628.Triple
