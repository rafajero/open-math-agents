import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card

/- Rafael Jerônimo de Lima e Silva with Codex.

A finite palette lemma motivated by Erdős 628. This is an auxiliary result.
In applications, r(Q) counts the colours visible in a second colouring
on the classes indexed by Q in the first, also counting a distinguished colour.
The proof uses the standard uncrossing of tight sets. The assumptions on
the rank and on small sets must be proved separately in each application.
-/
namespace PaletteCore
open Finset
variable {A : Type} [Fintype A] [DecidableEq A]

/-- All affordable deletions avoid the same tight core. -/
theorem deletions (r : Finset A → ℕ) (m d : ℕ)
    (submod : ∀ P Q, r (P ∪ Q) + r (P ∩ Q) ≤ r P + r Q)
    (lower : ∀ P, P.card ≤ r P)
    (top : r univ ≤ Fintype.card A)
    (gap : ∀ P, r P ≤ P.card → m ≤ P.card) :
    ∃ C : Finset A, m ≤ C.card ∧ r C = C.card ∧
      (∀ Q, r Q ≤ Q.card → C ⊆ Q) ∧
      ((univ.powersetCard d).filter (fun P => r (univ \ P) ≤ Fintype.card A - d)).card ≤
        (Fintype.card A - m).choose d := by
  classical
  let L := univ.filter fun P : Finset A => r P ≤ P.card
  have full : univ ∈ L := mem_filter.mpr ⟨mem_univ _,by rw [card_univ];exact top⟩
  obtain ⟨C,u,best⟩ := exists_min_image L Finset.card ⟨_,full⟩
  have l := (mem_filter.mp u).2
  have n := gap C l
  have core (Q) (q : r Q ≤ Q.card) : C ⊆ Q := by
    have z := submod C Q
    have w := card_union_add_card_inter C Q
    have v := lower (C ∪ Q)
    have b := best (C ∩ Q) (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    exact (eq_of_subset_of_card_le inter_subset_left b) ▸
      (show C ∩ Q ⊆ Q from inter_subset_right)
  refine ⟨C,n,le_antisymm l (lower C),core,?_⟩
  apply le_trans (b := ((univ \ C).powersetCard d).card)
  · apply card_le_card
    intro P a
    obtain ⟨b,y⟩ := mem_filter.mp a
    have p := (mem_powersetCard.mp b).2
    have h := core (univ \ P) (by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,p];exact y)
    exact mem_powersetCard.mpr ⟨fun i t => mem_sdiff.mpr ⟨mem_univ _,
      fun j => (mem_sdiff.mp (h j)).2 t⟩,p⟩
  rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ]
  exact Nat.choose_le_choose d (Nat.sub_le_sub_left n _)

end PaletteCore
