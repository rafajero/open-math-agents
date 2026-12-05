import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset
namespace A240712.Interval
open scoped BigOperators
/-- If the total number of excluded lifts is below K, a common lift survives. -/
theorem survivor {ι : Type*} [DecidableEq ι] {K : ℕ} (s : Finset ι)
    (bad : ι → Finset (Fin K)) (h : ∑ p ∈ s, (bad p).card < K) :
    ∃ i : Fin K, ∀ p ∈ s, i ∉ bad p := by
  classical
  by_contra! hall
  have sub : (Finset.univ : Finset (Fin K)) ⊆ s.biUnion bad := by
    intro i _
    obtain ⟨p,hp,hi⟩ := hall i
    exact Finset.mem_biUnion.mpr ⟨p,hp,hi⟩
  have le := Finset.card_le_card sub
  simp only [Finset.card_univ,Fintype.card_fin] at le
  exact (Nat.not_lt_of_ge (le.trans (Finset.card_biUnion_le))) h
#print axioms survivor
end A240712.Interval
