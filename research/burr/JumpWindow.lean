import WideFinal
namespace BurrP1.Twin.Spine.Jump
open Finset SimpleGraph Wide
open scoped Classical

/-- Slide an initial segment along a longer path. Only the positions
    satisfying P can be used as the first step away from the fixed pivot. -/
theorem window (P : ℕ → Prop) [DecidablePred P] (a d : ℕ)
    (ha : 2 ≤ a) (zero : P 0) :
    ∃ b ≤ a+2*d, P b ∧
      (d ≤ ((range b).filter P).card ∨ 2*((Ico b (b+a)).filter P).card ≤ a) := by
  let S := (range (a+2*d+1)).filter fun b => P b ∧ b ≤ 2*((range b).filter P).card
  have h0 : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),zero,by omega⟩
  obtain ⟨b,hb,top⟩ := S.exists_max_image id ⟨0,h0⟩
  obtain ⟨k,p,t⟩ := mem_filter.mp hb
  have := mem_range.mp k
  refine ⟨b,by omega,p,?_⟩
  by_cases big : d ≤ ((range b).filter P).card
  · exact .inl big
  right
  by_contra! dense
  let T := (Ico b (b+a)).filter P
  have start : b ∈ T := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,p⟩
  obtain ⟨j,hj,mx⟩ := T.exists_max_image id ⟨b,start⟩
  have gj : b ≤ j := mx _ start
  have lt := (mem_Ico.mp (mem_filter.mp hj).1).2
  change a < 2*T.card at dense
  have gt : b < j := by
    by_contra! le
    have sub : T ⊆ {b} := by
      intro x h
      have lo := (mem_Ico.mp (mem_filter.mp h).1).1
      have hi : x ≤ j := mx _ h
      exact mem_singleton.mpr (by omega)
    have h := card_le_card sub
    rw [card_singleton] at h
    omega
  have sub : (range b).filter P ∪ T.erase j ⊆ (range j).filter P := by
    apply union_subset
    · exact filter_subset_filter _ (range_mono gj)
    intro x h
    obtain ⟨ne,v⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne (mx x v) ne),(mem_filter.mp v).2⟩
  have dis : Disjoint ((range b).filter P) (T.erase j) := by
    apply Finset.disjoint_left.mpr
    intro x h g
    exact (not_lt.mpr (mem_Ico.mp (mem_filter.mp (mem_erase.mp g).2).1).1)
      (mem_range.mp (mem_filter.mp h).1)
  have cnt := card_le_card sub
  rw [card_union_of_disjoint dis] at cnt
  have := card_erase_add_one hj
  have jm : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hj).2,by omega⟩
  exact gt.not_ge (top _ jm)
#print axioms window
end BurrP1.Twin.Spine.Jump
