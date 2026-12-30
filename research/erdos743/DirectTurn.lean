import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-! Erdős 743, RC15. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Finite selection and edge accounting for the step of @kumagi.
The path realization and the induction on children are written separately. -/
namespace DirectTurn
open Finset
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

omit [DecidableEq I] in
theorem charge (A : Finset I) (T : Finset V) (f : I → V)
    (h : Set.InjOn f (↑A : Set I)) :
    (A.filter fun i => f i ∈ T).card ≤ T.card := by
  apply card_le_card_of_injOn f
  · exact fun _ hi => (mem_filter.mp hi).2
  · exact h.mono (filter_subset _ _)

/-- A local supply can use different path endpoints on different rows. -/
theorem localSupply (A used : Finset I) (bad : Finset V)
    (y : I → V) (owner : I → I) (loss : ℕ)
    (hy : Set.InjOn y (↑A : Set I))
    (pressure : (A.filter fun i => owner i ∈ used).card ≤ loss)
    (room : used.card + loss + bad.card < A.card) :
    ∃ i ∈ A, i ∉ used ∧ owner i ∉ used ∧ y i ∉ bad := by
  by_contra h
  let B := A.filter fun i => owner i ∈ used
  let C := A.filter fun i => y i ∈ bad
  have hb : B.card ≤ loss := pressure
  have hc : C.card ≤ bad.card := charge A bad y hy
  have cover : A ⊆ used ∪ (B ∪ C) := by
    intro i hi
    by_cases u : i ∈ used
    · exact mem_union_left _ u
    by_cases v : owner i ∈ used
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,v⟩))
    have w : y i ∈ bad := Classical.byContradiction fun n => h ⟨i,hi,u,v,n⟩
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,w⟩))
  have := card_le_card cover
  have := card_union_le used (B ∪ C)
  have := card_union_le B C
  omega

theorem single (A used : Finset I) (bad : Finset V) (y : I → V) (owner : I → I)
    (hy : Set.InjOn y (↑A : Set I)) (ho : Set.InjOn owner (↑A : Set I))
    (room : 2*used.card + bad.card < A.card) :
    ∃ i ∈ A, i ∉ used ∧ owner i ∉ used ∧ y i ∉ bad := by
  exact localSupply A used bad y owner used.card hy (charge A used owner ho) (by omega)

theorem unitRoom (a d b r u p i k : ℕ) (hb : 1 ≤ b) (hi : i < u) (hk : k ≤ p)
    (margin : 2*d+b+r+5*u+4*p ≤ a+5) :
    2*(2*i+k)+(b+r+i+2*k-1+d) < a-d := by omega

theorem pairRoom (a b r u p i k : ℕ) (hb : 1 ≤ b) (hi : i ≤ u) (hk : k < p)
    (margin : b+r+3*u+3*p ≤ a+3) :
    2*i+k+(b+r+i+2*k-1) < a := by omega

theorem balance (A B : Finset V) (old bridge ray : V)
    (ha : old ∈ A) (hb : bridge ∈ B) (dis : Disjoint A B)
    (fresh : ray ∉ A ∪ B) :
    Disjoint (insert bridge (A.erase old)) (insert ray (B.erase bridge)) ∧
    insert bridge (A.erase old) ∪ insert ray (B.erase bridge) =
      insert ray ((A ∪ B).erase old) := by
  have ne : old ≠ bridge := fun h => disjoint_left.mp dis ha (h.symm ▸ hb)
  constructor
  · rw [disjoint_left]
    intro x hx hy
    simp only [mem_insert, mem_erase] at hx hy
    rcases hx with rfl|hx <;> rcases hy with e|hy
    · exact fresh (mem_union_right _ (e ▸ hb))
    · exact hy.1 rfl
    · exact fresh (mem_union_left _ (e ▸ hx.2))
    · exact disjoint_left.mp dis hx.2 hy.2
  · ext x
    simp only [mem_union, mem_insert, mem_erase]
    by_cases e : x = bridge
    · simp [e, hb, ne.symm]
    by_cases f : x = old
    · have hn : old ∉ B := disjoint_left.mp dis ha
      simp [f, hn, ne]
    simp [e, f, or_left_comm]

end DirectTurn
