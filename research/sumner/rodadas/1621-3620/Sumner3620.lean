import Mathlib.Combinatorics.Hall.Finite

namespace Sumner3620
open Finset

/-- Slots in one tree component share a list. Hall inequalities need only
be checked on unions of entire components, with their slot multiplicities. -/
theorem matching_of_component_tests {I C E : Type*} [Fintype I]
    [DecidableEq C] [DecidableEq E] (group : I → C) (allowed : C → Finset E)
    (tests : ∀ J : Finset C,
      (univ.filter (fun i => group i ∈ J)).card ≤ (J.biUnion allowed).card) :
    ∃ f : I → E, Function.Injective f ∧ ∀ i, f i ∈ allowed (group i) := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i => allowed (group i))).mp
  intro A
  let J := A.image group
  have sub : A ⊆ univ.filter (fun i => group i ∈ J) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hi⟩
  have eq : J.biUnion allowed = A.biUnion (fun i => allowed (group i)) := by
    ext e
    simp [J]
  exact eq ▸ (le_trans (card_le_card sub) (tests J))

/-- A successful prefix remains successful after exposing additional rows. -/
theorem keep_prefix {I E : Type*} (small large : I → E → Prop)
    (inc : ∀ i e, small i e → large i e)
    (matched : ∃ f : I → E, Function.Injective f ∧ ∀ i, small i (f i)) :
    ∃ f : I → E, Function.Injective f ∧ ∀ i, large i (f i) := by
  obtain ⟨f,h,a⟩ := matched
  exact ⟨f,h,fun i => inc i _ (a i)⟩

set_option linter.hashCommand false
#print axioms matching_of_component_tests
#print axioms keep_prefix
end Sumner3620
