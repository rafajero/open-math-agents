import Triple

/- Erdős 628 P40. Rafael Jerônimo (@rafajero) with Codex.
   Counting the omissions of a new vertex on a set covered by one
   or two of the four old omission sets. -/
namespace E628.Exchange
open Finset

theorem budget {V : Type} [DecidableEq V] {Q U P : Finset V} {F : V → Finset V} {t : V}
    (uq : U ⊆ Q) (cov : P ⊆ U.biUnion F) (all : F t ⊆ Q.biUnion F)
    (size : (F t).card ≤ 3) (no : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → ¬ F t ⊆ F i ∪ F j)
    (four : Q.card = 4) (cases : U.card = 1 ∨ U.card = 2) :
    (F t ∩ P).card ≤ U.card := by
  have sum := card_sdiff_add_card_inter (F t) P
  by_contra! bad
  rcases cases with one|two
  · have sm : (F t \ P).card ≤ 1 := by omega
    obtain ⟨i,eq⟩ := card_eq_one.mp one
    rw [eq] at uq cov
    have iq := singleton_subset_iff.mp uq
    have pi : P ⊆ F i := by simpa using cov
    by_cases sub : F t ⊆ F i
    · obtain ⟨j,ej⟩ := card_pos.mp (show 0 < (Q.erase i).card by
        rw [card_erase_of_mem iq,four]; decide)
      obtain ⟨ji,jq⟩ := mem_erase.mp ej
      exact no i iq j jq ji.symm (sub.trans subset_union_left)
    obtain ⟨x,xt,xi⟩ := not_subset.mp sub
    obtain ⟨j,jq,xj⟩ := mem_biUnion.mp (all xt)
    have ne : i ≠ j := fun e => xi (e.symm ▸ xj)
    apply no i iq j jq ne
    intro y yt
    by_cases yi : y ∈ F i
    · exact mem_union_left _ yi
    have same := card_le_one.mp sm x (mem_sdiff.mpr ⟨xt,fun xp => xi (pi xp)⟩)
      y (mem_sdiff.mpr ⟨yt,fun yp => yi (pi yp)⟩)
    exact mem_union_right _ (same ▸ xj)
  · have tp : F t ⊆ P := sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (show (F t \ P).card = 0 by omega))
    obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp two
    rw [eq] at uq cov
    exact no i (uq (by simp)) j (uq (by simp)) ne (tp.trans (by simpa using cov))

#print axioms budget
end E628.Exchange
