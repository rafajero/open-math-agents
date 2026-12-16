import BRSharp
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 2200000
variable {D : ℕ}
omit [DecidableEq V] in
theorem budgetU (U : Finset V) (gap : Gap A D U) :
    (∑ x ∈ U, (D - (out A U x).card)) ≤ U.card := by
  have e := ledger A U gap
  have split : ∑ x ∈ U, (D - (out A U x).card) =
      ∑ x ∈ U, ((D-(out A univ x).card) + ((out A univ x).card-(out A U x).card)) :=
    sum_congr rfl fun x hx => by
      have := liftOut A x U
      have := (gap.2 _ hx).1
      omega
  rw [split,sum_add_distrib]
  omega
#print axioms budgetU

omit [DecidableEq V] in
theorem fewPoor (U : Finset V) (gap : Gap A D U) :
    5*(U.filter fun x => (out A U x).card+4 < D).card ≤ U.card := by
  have h : ∀ x ∈ U, (if (out A U x).card+4 < D then 5 else 0) ≤ D - (out A U x).card := by
    intro x _;split <;> omega
  have e := (sum_le_sum h).trans (budgetU A U gap)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm] at e
  exact e
#print axioms fewPoor

omit [DecidableEq V] in
include ori in
theorem richIn (U : Finset V) (gap : Gap A D U) (hd : 8≤D)
    (size : U.card ≤ 2*D) (x : V) (xu : x∈U) :
    ∃ z ∈ U,z ≠ x ∧ A z x ∧ D ≤ (out A U z).card+4 := by
  let L := U.filter fun v => (out A U v).card+4 < D
  have a : 5*L.card ≤ U.card := fewPoor A U gap
  have := (gap.2 x xu).1
  have := (gap.2 x xu).2.1
  obtain ⟨z,hz,zl⟩ := exists_mem_notMem_of_card_lt_card
    (show L.card < (inc A U x).card by omega)
  obtain ⟨zu,e⟩ := mem_filter.mp hz
  exact ⟨z,zu,by rintro rfl;exact ori _ _ e e,e,le_of_not_gt fun bad => zl (mem_filter.mpr ⟨zu,bad⟩)⟩
#print axioms richIn

omit [Fintype V] [DecidableEq V] in
theorem crossing (U T : Finset V) :
    ∑ x ∈ U,(out A T x).card = ∑ y ∈ T,(inc A U y).card := by
  simp only [inc,out,card_filter]
  exact sum_comm
#print axioms crossing

theorem commonFour (U : Finset V) (gap : Gap A D U) (hd : 8≤D)
    (size : U.card ≤ 2*D) (x : V) (xu : x∈U) (full : (out A U x).card = D) :
    ∃ z ∈ U,z ≠ x ∧ 4 ≤ ((out A U x) ∩ (out A U z)).card ∧
      D ≤ (out A U z).card+4 := by
  let T := out A U x
  have ts : T ⊆ U := filter_subset _ _
  have tc : T.card=D := full
  have lower : T.card*(D-1) ≤ ∑ y ∈ T,(inc A U y).card := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun y hy => ?_
    have := (gap.2 _ (ts hy)).1
    have := (gap.2 _ (ts hy)).2.1
    omega
  rw [tc,← crossing] at lower
  by_contra! no
  have cap : ∀ z ∈ U.erase x, 5*(out A T z).card ≤
      15 + (D-8)*(D-(out A U z).card) := by
    intro z hz
    obtain ⟨ne,zu⟩ := mem_erase.mp hz
    have sub : out A T z ⊆ out A U x ∩ out A U z :=
      fun y hy => mem_inter.mpr ⟨(mem_filter.mp hy).1,(filter_subset_filter _ ts) hy⟩
    have s := card_le_card sub
    have le := card_le_card (inter_subset_right (s₁:=out A U x) (s₂:=out A U z))
    by_cases ok : D ≤ (out A U z).card+4
    · by_contra! h
      have := no z zu ne (by omega)
      omega
    have := Nat.mul_le_mul_left (D-8) (show 5 ≤ D-(out A U z).card by omega)
    omega
  have cost := sum_le_sum cap
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at cost
  have ec := card_erase_add_one xu
  have sum := add_sum_erase U (fun z => (out A T z).card) xu
  have u : (out A T x).card ≤ D := (card_le_card (filter_subset _ _)).trans tc.le
  have e : ∑ z ∈ U.erase x, (D-(out A U z).card) ≤ 2*D :=
    (sum_le_sum_of_subset (erase_subset _ _)).trans ((budgetU A U gap).trans size)
  have cost2 := Nat.mul_le_mul_left (D-8) e
  have cmp : 35*D+(D-8)*(2*D) ≤ 5*(D*(D-1)) := by
    rw [← Nat.mul_assoc (D-8),← Nat.add_mul,Nat.mul_comm D (D-1),← Nat.mul_assoc]
    apply Nat.mul_le_mul_right;omega
  omega
#print axioms commonFour
end BurrP1.Twin.Spine.Multi.Seven
