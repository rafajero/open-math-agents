/- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 20 Dec 2026.
   A local incidence bound for the marked bipartite embedding step
   in Erdos 580. No claim of a solution of the general problem. -/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset
namespace E580.BridgeL
variable {C V : Type} [DecidableEq V]

/-- Either find two columns sharing a row distinct from a prescribed
entry of the first column, or lose at most one incidence per column
after the first. The marks need not be in the surviving region. -/
theorem overlap (A : C → Finset V) (mark : C → V) (J : Finset C)
    (nonempty : J.Nonempty)
    (fail : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ A i, x ∈ A j → x = mark i) :
    (∑ j ∈ J, (A j).card) + 1 ≤ (J.biUnion A).card + J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => simp at nonempty
  | @insert i J h ih =>
    by_cases pos : J.Nonempty
    · have prev := ih pos (fun a ha b hb => fail a (mem_insert_of_mem ha)
        b (mem_insert_of_mem hb))
      have sub : A i ∩ J.biUnion A ⊆ {mark i} := by
        intro x hx
        obtain ⟨l,r⟩ := mem_inter.mp hx
        obtain ⟨j,hj,m⟩ := mem_biUnion.mp r
        exact mem_singleton.mpr (fail i (mem_insert_self _ _) j (mem_insert_of_mem hj)
          (fun e => h (e.symm ▸ hj)) x l m)
      have c := card_le_card sub
      rw [card_singleton] at c
      have eq := card_union_add_card_inter (A i) (J.biUnion A)
      rw [sum_insert h,biUnion_insert,card_insert_of_notMem h]
      omega
    rw [not_nonempty_iff_eq_empty.mp pos]
    simp

theorem bridge (A : C → Finset V) (W R : Finset V) (J : Finset C)
    (touch : C → Finset V) (mark : ∀ i ∈ J, ∃ x ∈ W, x ∈ touch i)
    (sub : ∀ i ∈ J, A i ⊆ R) (large : R.card + J.card ≤ ∑ i ∈ J, (A i).card)
    (pos : J.Nonempty) :
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ ∃ x ∈ A i, x ∈ A j ∧ ∃ y ∈ W, y ∈ touch i ∧ x ≠ y := by
  classical
  obtain ⟨b,hb⟩ := pos
  obtain ⟨d,_,_⟩ := mark b hb
  have choice : ∀ i, ∃ y, i ∈ J → y ∈ W ∧ y ∈ touch i := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨z,hz,h⟩ := mark i hi
      exact ⟨z,fun _ => ⟨hz,h⟩⟩
    exact ⟨d,fun a => (hi a).elim⟩
  choose f hf using choice
  by_contra! no
  have bound := overlap A f J ⟨b,hb⟩ (fun i hi j hj ne x a c =>
    no i hi j hj ne x a c (f i) (hf i hi).1 (hf i hi).2)
  have incl : J.biUnion A ⊆ R := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    exact sub i hi h
  have := card_le_card incl
  omega
end E580.BridgeL
