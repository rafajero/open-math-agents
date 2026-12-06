import Sumner_TwoLeafPools
namespace SumnerLocal.Round107
open Finset
variable {X : Type*} [DecidableEq X]
/-- If every positive exterior were productive, three cost-four rows and
five further productive rows would already cost 27. Removing an unproductive
row preserves blocking. The lower bound 24 for that remainder is R101. -/
theorem extension_of_all_blocked (S A H : Finset X) (cost : X → Nat)
    (total : ∑ x ∈ S, cost x = 25) (eight : 8 ≤ S.card)
    (active : A ⊆ S) (heavy : H ⊆ A) (three : 3 ≤ H.card)
    (prices : ∀ x ∈ A, 3 + (if x ∈ H then 1 else 0) ≤ cost x)
    (positive : ∀ x ∈ S, 0 < cost x)
    (lower : ∀ x ∈ S, x ∉ A → 24 ≤ ∑ y ∈ S.erase x, cost y) :
    ∃ x ∈ S, x ∉ A ∧ cost x=1 ∧ (∑ y ∈ S.erase x, cost y)=24 := by
  classical
  have proper : ¬ S ⊆ A := by
    intro sub
    have h := sum_le_sum (s:=S) (f:=fun x => 3+(if x ∈ H then 1 else 0 : Nat))
      (g:=cost) (fun i hi => prices i (sub hi))
    have hf : (S.filter (· ∈ H)) = H := by
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨active (heavy hx),hx⟩⟩
    simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,hf,total] at h
    change S.card*3 + H.card ≤ 25 at h
    omega
  obtain ⟨x,hx,off⟩ := Finset.not_subset.mp proper
  have eq := sum_erase_add _ cost hx
  have lo := lower x hx off
  have hp := positive x hx
  exact ⟨x,hx,off,by omega,by omega⟩

/-- Capacity needed for a disjoint family of trees including singletons. -/
theorem reservation_cost (pieces : Finset X) (m : X → Nat)
    (pos : ∀ x ∈ pieces, 0<m x) :
    (∑ x ∈ pieces, (if m x=1 then 1 else 2*m x-2)) + 2*pieces.card =
    2*(∑ x ∈ pieces, m x) + (pieces.filter fun x => m x=1).card := by
  have eq := sum_congr (s₁:=pieces) (s₂:=pieces) rfl
    (f:=fun x => (if m x=1 then 1 else 2*m x-2)+2)
    (g:=fun x => 2*m x+(if m x=1 then 1 else 0)) (by
      intro x hx
      have := pos x hx
      by_cases h : m x=1
      · simp [h]
      · simp [h]; omega)
  simpa [sum_add_distrib,←mul_sum,←sum_mul,sum_boole,Nat.mul_comm] using eq

set_option linter.hashCommand false
#print axioms extension_of_all_blocked
#print axioms reservation_cost
end SumnerLocal.Round107
