import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace A240712
/-- Five candidate pairs with injective left and right residues survive two
forbidden residues on each side, regardless of where these residues are. -/
theorem matching_survivor {α β : Type*} [DecidableEq α] [DecidableEq β]
    (left : Fin 5 → α) (right : Fin 5 → β)
    (hl : Function.Injective left) (hr : Function.Injective right)
    (a : Finset α) (b : Finset β) (ha : a.card ≤ 2) (hb : b.card ≤ 2) :
    ∃ i, left i ∉ a ∧ right i ∉ b := by
  classical
  let L := Finset.univ.filter (fun i => left i ∈ a)
  let R := Finset.univ.filter (fun i => right i ∈ b)
  have subL : L.image left ⊆ a := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hi).2
  have subR : R.image right ⊆ b := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hi).2
  have hL := Finset.card_le_card subL
  have hR := Finset.card_le_card subR
  rw [Finset.card_image_of_injective _ hl] at hL
  rw [Finset.card_image_of_injective _ hr] at hR
  by_contra! h
  have sub : (Finset.univ : Finset (Fin 5)) ⊆ L ∪ R := by
    intro i _
    by_cases hi : left i ∈ a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩)
  have h5 := (Finset.card_le_card sub).trans (Finset.card_union_le L R)
  simp only [Finset.card_univ,Fintype.card_fin] at h5
  omega
#print axioms matching_survivor
end A240712
