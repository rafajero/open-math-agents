import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-! Erdős 743, RC14. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Local selection for the step of @kumagi. The rotation and tree embedding
are separate written arguments. These lemmas verify only the finite choices. -/
namespace TwoLinePivot
open Finset
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

theorem avoid (rows used : Finset I) (bad : Finset V) (x : I → V)
    (inj : Set.InjOn x (↑rows : Set I)) (h : used.card + bad.card < rows.card) :
    ∃ i ∈ rows, i ∉ used ∧ x i ∉ bad := by
  by_contra hn
  have cap : (rows \ used).card ≤ bad.card := by
    apply card_le_card_of_injOn x
    · intro i hi
      obtain ⟨hr,hu⟩ := mem_sdiff.mp hi
      exact Classical.byContradiction fun he => hn ⟨i,hr,hu,he⟩
    · exact inj.mono sdiff_subset
  have := card_sdiff_add_card rows used
  have hs : rows.card ≤ (rows ∪ used).card := card_le_card subset_union_left
  omega

theorem escape (rows : Finset I) (head : I) (f : I → I)
    (mem : head ∈ rows) (inj : Set.InjOn f (↑rows : Set I))
    (miss : ∀ i ∈ rows, f i ≠ head) : ∃ i ∈ rows, f i ∉ rows := by
  by_contra h
  have cap : rows.card ≤ (rows.erase head).card := by
    apply card_le_card_of_injOn f _ inj
    intro i hi
    exact mem_erase.mpr ⟨miss i hi, Classical.byContradiction fun e => h ⟨i,hi,e⟩⟩
  have := card_erase_lt_of_mem mem
  omega

theorem rotateChoice (rows used : Finset I) (bad : Finset V) (x : I → V)
    (a b d u j s : ℕ) (inj : Set.InjOn x (↑rows : Set I))
    (cand : a ≤ rows.card + d) (usedRows : used.card ≤ u+j-1)
    (idx : 1 ≤ j) (lim : j ≤ u) (hb : 1 ≤ b)
    (size : 2 ≤ s) (short : s+j ≤ d+b+u+1)
    (blocked : bad.card ≤ (s-2)+(b-1)+(u-1)+(j-1))
    (bound : 2*d+2*b+4*u ≤ a+4) :
    ∃ i ∈ rows, i ∉ used ∧ x i ∉ bad := by
  apply avoid rows used bad x inj
  omega

theorem residual (b u p r a k : ℕ) (roots : r ≤ u+p) (prev : k < p)
    (bound : b+3*u+4*p ≤ a+2) :
    (u+1+k) + (b+r+u+2*k-1) < a := by omega

theorem concentrated (m b t u p : ℕ) (small : 4*t+2+4*u ≤ m)
    (pairs : t+1+3*u+4*p ≤ m)
    (size : b = t+3) :
    2*t+2*b+4*u ≤ m+4 ∧ b+3*u+4*p ≤ m+2 := by omega

end TwoLinePivot
