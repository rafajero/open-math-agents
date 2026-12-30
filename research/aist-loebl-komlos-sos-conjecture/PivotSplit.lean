/- Erdős 580. OH16. Rafael Jerônimo de Lima e Silva with Codex.
Two families of pivot lists as in OH15.8. The choice is made once per
pivot, before assigning individual representatives. This is a finite
allocation theorem only. It does not prove existence of the two families. -/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace E580.OH16
open Finset

variable {I P H : Type*}

/-- A whole-block selection with an upper bound on the overshoot. -/
theorem wholeBlocks (s : Finset P) (w : P → ℕ) (p c : ℕ)
    (room : 2 * p ≤ c + 2) (enough : p ≤ ∑ x ∈ s, w x)
    (small : ∀ x ∈ s, w x ≤ c) :
    ∃ t ⊆ s, p ≤ ∑ x ∈ t, w x ∧ (∑ x ∈ t, w x) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, enough, by simp⟩
  | @insert a s ha ih =>
    have wa := small a (mem_insert_self a s)
    by_cases h : p ≤ w a
    · exact ⟨{a}, singleton_subset_iff.mpr (mem_insert_self a s), by simpa using h, by simpa using wa⟩
    by_cases e : p ≤ ∑ x ∈ s, w x
    · obtain ⟨t,ht,l,u⟩ := ih e (fun x hx => small x (mem_insert_of_mem hx))
      exact ⟨t, ht.trans (subset_insert a s), l, u⟩
    · exact ⟨insert a s, Subset.rfl, enough, by rw [sum_insert ha]; omega⟩

/-- Both palettes receive at least p requests, with no pivot split. -/
theorem splitPivots [DecidableEq P] (s : Finset P) (w : P → ℕ) (p : ℕ)
    (enough : p ≤ ∑ x ∈ s, w x) (room : 3 * p ≤ (∑ x ∈ s, w x) + 2)
    (small : ∀ x ∈ s, w x + p ≤ ∑ y ∈ s, w y) :
    ∃ t ⊆ s, p ≤ ∑ x ∈ t, w x ∧ p ≤ ∑ x ∈ s \ t, w x := by
  obtain ⟨t,ht,l,u⟩ := wholeBlocks s w p ((∑ x ∈ s, w x) - p)
    (by omega) enough (fun x hx => by have := small x hx; omega)
  have eq := sum_sdiff (f := w) ht
  exact ⟨t,ht,l,by omega⟩

variable [Fintype I] [DecidableEq P] [DecidableEq H]

/-- Demand of any set of tickets whose owners lie in the specified palette. -/
theorem ticketBound (o : I → P) (t : Finset P) (A : Finset I)
    (ht : ∀ i ∈ A, o i ∈ t) :
    A.card ≤ ∑ x ∈ t, (univ.filter fun i => o i = x).card := by
  rw [card_eq_sum_card_fiberwise (f := o) (t := t) ht]
  exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (subset_univ _))

/-- Choose one palette for each owner and realize every request after any
common deletion. Cross-union bounds are only needed for distinct owners. -/
theorem pivotRepresentatives [Fintype P] (o : I → P) (L R : I → Finset H) (p h : ℕ)
    (enough : p ≤ Fintype.card I) (room : 3 * p ≤ Fintype.card I + 2)
    (small : ∀ x, (univ.filter fun i => o i = x).card + p ≤ Fintype.card I)
    (left : ∀ i, Fintype.card I + h ≤ (L i).card + p)
    (right : ∀ i, Fintype.card I + h ≤ (R i).card + p)
    (cross : ∀ i j, o i ≠ o j → Fintype.card I + h ≤ (L i ∪ R j).card) :
    ∃ t : Finset P, ∀ F : Finset H, F.card ≤ h →
      ∃ f : I → H, Function.Injective f ∧
        ∀ i, f i ∈ (if o i ∈ t then L i else R i) \ F := by
  classical
  let w := fun x => (univ.filter fun i => o i = x).card
  have total : (∑ x, w x) = Fintype.card I := by
    exact (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := o)
      (fun i _ => mem_univ _)).symm
  obtain ⟨t,ht,lt,rt⟩ := splitPivots univ w p (by rwa [total]) (by rwa [total])
    (fun x _ => by rw [total]; exact small x)
  have sum := sum_sdiff (f := w) ht
  rw [total] at sum
  refine ⟨t, ?_⟩
  intro F cost
  let S := fun i => if o i ∈ t then L i else R i
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i => S i \ F)).mp
  intro A
  rcases eq_empty_or_nonempty A with he | ne
  · simp [he]
  have sub : ∀ i ∈ A, S i ⊆ A.biUnion (fun j => S j \ F) ∪ F := by
    intro i hi x hx
    by_cases g : x ∈ F
    · exact mem_union_right _ g
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hx,g⟩⟩)
  have ub := card_union_le (A.biUnion (fun j => S j \ F)) F
  by_cases l : ∀ i ∈ A, o i ∈ t
  · obtain ⟨i,hi⟩ := ne
    have bound : A.card ≤ ∑ x ∈ t, w x := ticketBound o t A l
    have u := card_le_card (sub i hi)
    rw [show S i = L i by simp [S,l i hi]] at u
    have := left i
    omega
  by_cases r : ∀ i ∈ A, o i ∉ t
  · obtain ⟨j,hj⟩ := ne
    have bound : A.card ≤ ∑ x ∈ univ \ t, w x :=
      ticketBound o _ A fun i hi => mem_sdiff.mpr ⟨mem_univ _,r i hi⟩
    have u := card_le_card (sub j hj)
    rw [show S j = R j by simp [S,r j hj]] at u
    have := right j
    omega
  push Not at l r
  obtain ⟨i,hi,li⟩ := r
  obtain ⟨j,hj,rj⟩ := l
  have u := card_le_card (union_subset (sub i hi) (sub j hj))
  rw [show S i = L i by simp [S,li], show S j = R j by simp [S,rj]] at u
  have := cross i j (fun e => rj (e ▸ li))
  have := card_le_univ A
  omega

end E580.OH16
