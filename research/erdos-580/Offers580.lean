/- Erdős 580, P03-A. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Auxiliary results only. No proof of R1.H2. Uses Mathlib finite sets and Hall. -/
import Mathlib.Combinatorics.Hall.Finite
open Finset
namespace E580.Dry
variable {V : Type} [DecidableEq V]

theorem partialHall {n r : Nat} (S : Fin n → Finset V) (hr : r ≤ n)
    (cut : ∀ J : Finset (Fin n), J.card ≤ (J.biUnion S).card + (n-r)) :
    ∃ f : Fin n → V ⊕ Fin (n-r), Function.Injective f ∧
      (∀ i y, f i = Sum.inl y → y ∈ S i) ∧
      r ≤ (univ.filter fun i => (f i).isLeft).card := by
  classical
  let T := fun i => (S i).disjSum (univ : Finset (Fin (n-r)))
  have h : ∀ J : Finset (Fin n), J.card ≤ (J.biUnion T).card := by
    intro J
    by_cases hj : J.Nonempty
    · obtain ⟨a,ha⟩ := hj
      have u : (J.biUnion S).disjSum (univ : Finset (Fin (n-r))) ⊆ J.biUnion T := by
        intro z hz
        cases z with
        | inl y =>
          obtain ⟨i,hi,hy⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hz)
          exact mem_biUnion.mpr ⟨i,hi,inl_mem_disjSum.mpr hy⟩
        | inr y => exact mem_biUnion.mpr ⟨a,ha,inr_mem_disjSum.mpr (mem_univ _)⟩
      apply le_trans _ (card_le_card u)
      simpa using cut J
    · simp [not_nonempty_iff_eq_empty.mp hj]
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp h
  refine ⟨f,inj,?_,?_⟩
  · intro i y e
    have u := hf i
    rw [e] at u
    exact inl_mem_disjSum.mp u
  let I := univ.filter fun i => (f i).isLeft
  have s : (univ \ I).image f ⊆ (∅ : Finset V).disjSum (univ : Finset (Fin (n-r))) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have := (mem_sdiff.mp hi).2
    cases e : f i <;> simp_all [I]
  have c := card_le_card s
  rw [card_image_of_injective _ inj, card_sdiff_of_subset (subset_univ _)] at c
  simp only [card_disjSum,card_empty,zero_add,card_univ,Fintype.card_fin] at c
  change r ≤ I.card
  omega

theorem starts {n r b : Nat} (S : Fin n → Finset V) (hr : 2*r+2*b ≤ n+2)
    (size : r ≤ n) (cut : ∀ J : Finset (Fin n), J.Nonempty →
      J.card < 2*((J.biUnion S).card+b)) :
    ∃ f : Fin n → V ⊕ Fin (n-r), Function.Injective f ∧
      (∀ i y, f i = Sum.inl y → y ∈ S i) ∧
      r ≤ (univ.filter fun i => (f i).isLeft).card := by
  apply partialHall S size
  intro J
  by_cases h : J.Nonempty
  · have := cut J h
    have j := card_le_univ J
    rw [Fintype.card_fin] at j
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]
end E580.Dry
