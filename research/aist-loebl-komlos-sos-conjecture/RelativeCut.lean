/- Erdős 580. Relative cuts for an extension with interchangeable representatives.
Rafael Jerônimo de Lima e Silva with Codex. Auxiliary finite incidence results.
The graph reconstruction that controls exceptional pairs is a separate input. -/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open Finset
namespace E580.OH11
variable {V : Type*} [DecidableEq V]

/-- The available rows may include the replacement itself. -/
def Repair (D : Finset V) (alt fresh : V → Finset V) (j : ℕ) (x : V) : Prop :=
  ∃ y ∈ alt x, y ∉ D ∧ ∃ S ⊆ fresh x, S.card = j ∧ y ∉ S ∧ Disjoint S D

theorem blocked (D : Finset V) (alt fresh : V → Finset V) (j : ℕ) (x : V)
    (enough : j < (fresh x).card) (free : Disjoint (fresh x) D)
    (no : ¬ Repair D alt fresh j x) : alt x ⊆ D := by
  intro y hy
  by_contra h
  apply no
  have room : j ≤ ((fresh x).erase y).card := by
    by_cases b : y ∈ fresh x
    · rw [card_erase_of_mem b]
      omega
    · rw [erase_eq_of_notMem b]
      exact enough.le
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq room
  have inside := sub.trans (erase_subset _ _)
  exact ⟨y,hy,h,S,inside,size,fun w => notMem_erase _ _ (sub w),free.mono_left inside⟩

/-- Failed repairs charge the extension E. Allow different reserve sizes. -/
theorem reserveCharge (A P D E : Finset V) (alt fresh : V → Finset V) (j : ℕ)
    (sep : (P : Set V).PairwiseDisjoint alt)
    (outside : ∀ x ∈ P, alt x ∩ D ⊆ E)
    (room : ∀ x ∈ P ∩ A, j < (fresh x).card)
    (free : ∀ x ∈ P ∩ A, Disjoint (fresh x) D)
    (no : ∀ x ∈ P ∩ A, ¬ Repair D alt fresh j x) :
    ∑ x ∈ P ∩ A, (alt x).card ≤ E.card := by
  have dis : (↑(P ∩ A) : Set V).PairwiseDisjoint alt := by
    intro x hx y hy ne
    exact sep (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne
  rw [← card_biUnion dis]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
  exact outside x (mem_inter.mp hx).1
    (mem_inter.mpr ⟨h,blocked D alt fresh j x (room x hx) (free x hx) (no x hx) h⟩)

/-- Only the double-active pairs contribute an extra unit. -/
theorem pairedCharge (A G T bad : Finset V) (mate : V → V)
    (inj : Set.InjOn mate ↑G)
    (single : ∀ x ∈ G ∩ A, x ∉ bad → mate x ∈ T \ A) :
    (G ∩ A).card + (T ∩ A).card ≤ T.card + bad.card := by
  have bound : ((G ∩ A) \ bad).card ≤ (T \ A).card := by
    apply card_le_card_of_injOn mate
    · intro x hx
      exact single x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    · exact inj.mono (fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).1)
  have hs := card_sdiff_add_card_inter T A
  have ht := card_le_card_sdiff_add_card (s := G ∩ A) (t := bad)
  omega

/-- A relative cut with fixed rows Q, exceptional positions H, replaceable
connectors P, and matched connector-row pairs from G into T. -/
theorem relativeCut (A Q H P D E G T bad : Finset V)
    (alt fresh : V → Finset V) (mate : V → V) (j b : ℕ) (pos : 0 < b)
    (cover : A ⊆ Q ∪ H ∪ (P ∩ A) ∪ (G ∩ A) ∪ (T ∩ A))
    (sep : (P : Set V).PairwiseDisjoint alt)
    (outside : ∀ x ∈ P, alt x ∩ D ⊆ E)
    (multiplicity : ∀ x ∈ P, b ≤ (alt x).card)
    (room : ∀ x ∈ P ∩ A, j < (fresh x).card)
    (free : ∀ x ∈ P ∩ A, Disjoint (fresh x) D)
    (no : ∀ x ∈ P ∩ A, ¬ Repair D alt fresh j x)
    (inj : Set.InjOn mate ↑G)
    (single : ∀ x ∈ G ∩ A, x ∉ bad → mate x ∈ T \ A) :
    A.card ≤ Q.card + H.card + T.card + bad.card + min P.card (E.card / b) := by
  have cost := reserveCharge A P D E alt fresh j sep outside room free no
  have hb : (P ∩ A).card ≤ E.card / b := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    calc
      _ = ∑ _x ∈ P ∩ A, b := by simp
      _ ≤ _ := (sum_le_sum fun x hx => multiplicity x (mem_inter.mp hx).1).trans cost
  have hc := card_le_card (show P ∩ A ⊆ P from inter_subset_left)
  have ht := pairedCharge A G T bad mate inj single
  have h := (card_le_card cover).trans (card_union_le _ _)
  have h1 := card_union_le (Q ∪ H ∪ (P ∩ A)) (G ∩ A)
  have h2 := card_union_le (Q ∪ H) (P ∩ A)
  have h3 := card_union_le Q H
  omega

/-- Each lost unit of branching is paid for by a non-clean row. -/
theorem trunkCredit (a r z removed clean mass err : ℕ)
    (supply : a ≤ clean + 2*r + z + err) (packed : clean + removed ≤ mass)
    (sub : removed ≤ z) :
    74*a ≤ 74*mass + 100*(z-removed) + 148*r + 74*err := by
  omega

end E580.OH11

