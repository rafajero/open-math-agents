import BRStage
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000
variable {D : ℕ}

def level (D : ℕ) (U : Finset V) := U.filter fun x => (out A univ x).card = D

omit [DecidableEq V] in
/-- Cost of missing the upper degree and of spending edges outside the block. -/
theorem ledger (U : Finset V) (gap : Gap A D U) :
    2*(∑ x ∈ U, (D - (out A univ x).card)) +
    (∑ x ∈ U, ((out A univ x).card - (out A U x).card)) ≤ U.card := by
  have swap : ∑ x ∈ U, (inc A U x).card = ∑ x ∈ U, (out A U x).card := by
    simp only [inc,out,card_filter]
    exact sum_comm
  have h (x) (hx : x∈U) : 2*(D - (out A univ x).card) +
      ((out A univ x).card - (out A U x).card) + (out A U x).card ≤
        1+(inc A U x).card := by
    have := (gap.2 x hx).1
    have := (gap.2 x hx).2.1
    have := liftOut A x U
    omega
  have u := sum_le_sum h
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,swap] at u
  omega

theorem half (U : Finset V) (gap : Gap A D U) :
    U.card ≤ 2*(level A D U).card := by
  have ub : (U \ level A D U).card ≤ ∑ x ∈ U, (D - (out A univ x).card) := by
    have h : ∀ x ∈ U, (if (out A univ x).card ≠ D then 1 else 0) ≤ D-(out A univ x).card := by
      intro x hx
      have := (gap.2 x hx).1
      split <;> omega
    have e := sum_le_sum h
    have same : U \ level A D U = U.filter fun x => (out A univ x).card ≠ D := by
      ext x;simp [level];tauto
    rw [same]
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at e
    exact e
  have sub : level A D U ⊆ U := filter_subset _ _
  have := card_sdiff_add_card_eq_card sub
  have := ledger A U gap
  omega

include ori in
theorem pressureBound (U : Finset V) (gap : Gap A D U) :
    2*D ≤ U.card+1 ∧ D ≤ (level A D U).card := by
  have h := BurrP1.Batch.LocalMove.pressure (⟨A⟩ : Digraph V) false ori U gap.1 (r:=D-1)
    (fun x hx => by
      have := (gap.2 x hx).1
      have := (gap.2 x hx).2.1
      exact le_trans (show D-1 ≤ (inc A U x).card by omega) (card_le_card fun y hy =>
        mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩))
  have := half A U gap
  constructor <;> omega

/-- In the original orientation the exact degree is an indegree. -/
def scarce (D : ℕ) :=
  (univ.filter fun x => (out A univ x).card = D ∧ D+5 ≤ (inc A univ x).card).card < D

include ori in
theorem gapFree (h : scarce A D) (U : Finset V) : ¬Gap A D U := by
  intro gap
  have sub : level A D U ⊆ univ.filter fun x =>
      (out A univ x).card = D ∧ D+5 ≤ (inc A univ x).card := by
    intro x hx
    obtain ⟨mem,e⟩ := mem_filter.mp hx
    have := (gap.2 _ mem).2.2
    exact mem_filter.mpr ⟨mem_univ _,e,by omega⟩
  exact h.not_ge ((pressureBound A ori U gap).2.trans (card_le_card sub))

#print axioms ledger
#print axioms half
#print axioms pressureBound
#print axioms gapFree
end BurrP1.Twin.Spine.Multi.Seven
