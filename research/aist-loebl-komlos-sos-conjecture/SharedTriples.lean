/- Erdős 580, OH12. Rafael Jerônimo de Lima e Silva with Codex.
The triple averaging argument was proposed by rev12. These are finite list
and budget lemmas. The tree, exposure and path arguments are separate. -/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace E580.OH12
open Finset
variable {I V : Type*} [DecidableEq V]
def deg (S : Finset I) (A : I → Finset V) (w : V) : ℕ :=
  ∑ i ∈ S, if w ∈ A i then 1 else 0

def common (U : Finset V) (A : I → Finset V) (i j k : I) :=
  U.filter fun w => w ∈ A i ∧ w ∈ A j ∧ w ∈ A k

theorem thirdMoment (S : Finset I) (U : Finset V) (A : I → Finset V) :
    ∑ w ∈ U, (deg S A w)^3 =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, (common U A i j k).card := by
  unfold deg
  simp only [pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  unfold common
  rw [card_filter]
  apply sum_congr rfl
  intro w _
  by_cases a : w ∈ A i <;> by_cases b : w ∈ A j <;> by_cases c : w ∈ A k <;>
    simp [a,b,c]

theorem cubicTangent (d b : ℕ) : 3 * b^2 * d ≤ d^3 + 2*b^3 := by
  have h : 0 ≤ ((d : ℤ) - b)^2 * (d + 2*(b : ℤ)) :=
    mul_nonneg (sq_nonneg _) (by omega)
  have t : 3*(b : ℤ)^2*d ≤ (d : ℤ)^3 + 2*(b : ℤ)^3 := by linarith
  exact_mod_cast t

theorem momentFloor (S : Finset I) (U : Finset V) (A : I → Finset V)
    (L b : ℕ) (large : ∀ i ∈ S, L ≤ (U ∩ A i).card) :
    3*b^2*(S.card*L) ≤ (∑ w ∈ U, (deg S A w)^3) + U.card*(2*b^3) := by
  have h : S.card * L ≤ ∑ w ∈ U, deg S A w := by
    unfold deg
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ S, L := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        rw [← card_filter]
        simpa [filter_mem_eq_inter] using large i hi
  calc
    _ ≤ 3*b^2 * ∑ w ∈ U, deg S A w := Nat.mul_le_mul_left _ h
    _ = ∑ w ∈ U, 3*b^2 * deg S A w := mul_sum _ _ _
    _ ≤ ∑ w ∈ U, ((deg S A w)^3 + 2*b^3) :=
      sum_le_sum fun _ _ => cubicTangent _ _
    _ = _ := by simp [sum_add_distrib]

variable [DecidableEq I]
theorem distinctTriple (S : Finset I) (U : Finset V) (A : I → Finset V)
    (L b r : ℕ) (large : ∀ i ∈ S, L ≤ (U ∩ A i).card)
    (gap : S.card^3*r + 3*S.card^2*U.card + U.card*(2*b^3) < 3*b^2*(S.card*L)) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      r < (common U A i j k).card := by
  by_contra bad
  have cap (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) (k : I) (hk : k ∈ S) :
      (common U A i j k).card ≤ r + (if i = j then U.card else 0) +
        (if i = k then U.card else 0) + (if j = k then U.card else 0) := by
    have le : (common U A i j k).card ≤ U.card := card_filter_le _ _
    by_cases ij : i = j
    · rw [if_pos ij]; omega
    by_cases ik : i = k
    · rw [if_pos ik]; omega
    by_cases jk : j = k
    · rw [if_pos jk]; omega
    have lr : (common U A i j k).card ≤ r := le_of_not_gt fun h =>
      bad ⟨i,hi,j,hj,k,hk,ij,ik,jk,h⟩
    omega
  have up : (∑ w ∈ U, (deg S A w)^3) ≤ S.card^3*r + 3*S.card^2*U.card := by
    rw [thirdMoment]
    refine le_trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
      sum_le_sum fun k hk => cap i hi j hj k hk) ?_
    simp [sum_add_distrib, sum_ite_eq, ← mul_sum]
    ring_nf
    omega
  have low := momentFloor S U A L b large
  omega


omit [DecidableEq I] in
/-- All roots can wait until the excluded set has been chosen. No
disjointness of their menus or independence of the exclusions is needed. -/
theorem deferred [Fintype I] (A : I → Finset V) (b t : ℕ)
    (large : ∀ i, b + 2*t ≤ (A i).card) (D E : Finset V)
    (base : D.card + Fintype.card I ≤ b) (suffix : E.card ≤ 2*t) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ A i \ (D ∪ E) := by
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro s
  rcases s.eq_empty_or_nonempty with h|⟨i,hi⟩
  · simp [h]
  have sub : A i \ (D ∪ E) ⊆ s.biUnion (fun j => A j \ (D ∪ E)) :=
    subset_biUnion_of_mem (fun j => A j \ (D ∪ E)) hi
  apply le_trans _ (card_le_card sub)
  have h1 := card_union_le D E
  have h2 := card_le_card_sdiff_add_card (s := A i) (t := D ∪ E)
  have h3 := card_le_univ s
  specialize large i
  omega

/-- A dependent ternary uses two or three options. Failed repairs spend
the unused options in the suffix. Each dependent also saves one fixed row. -/
theorem twoOrThree (P A E : Finset V) (alts : V → Finset V) (t z : ℕ)
    (inc : P.card ≤ z) (cost : E.card ≤ 2*t)
    (reserve : ∀ x ∈ P, (if P.card ≤ 3*t then 2 else 1) ≤ (alts x).card)
    (dis : (P : Set V).PairwiseDisjoint alts)
    (blocked : ∀ x ∈ P ∩ A, alts x ⊆ E) :
    2*(P ∩ A).card ≤ t + P.card ∧
    2*z + (if P.card ≤ 3*t then 2 else 1)*P.card ≤ 3*(z+t) := by
  have hd : (↑(P ∩ A) : Set V).PairwiseDisjoint alts := by
    intro x hx y hy ne
    exact dis (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne
  have h : (if P.card ≤ 3*t then 2 else 1)*(P ∩ A).card ≤ 2*t := by
    calc
      _ = ∑ _x ∈ P ∩ A, (if P.card ≤ 3*t then 2 else 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ P ∩ A, (alts x).card :=
        sum_le_sum fun x hx => reserve x (mem_inter.mp hx).1
      _ = ((P ∩ A).biUnion alts).card := (card_biUnion hd).symm
      _ ≤ E.card := card_le_card (biUnion_subset.mpr blocked)
      _ ≤ _ := cost
  have q := card_le_card (show P ∩ A ⊆ P from inter_subset_left)
  split at h <;> split <;> omega

theorem hallMargin (a d z p m r v s err : ℕ)
    (charge : 2*r ≤ d-z+p) (hz : z ≤ d)
    (rows : a + 2*m + p ≤ v + 3*z + err)
    (loss : s + z ≤ d + m + r + err) :
    2*s + a ≤ v + 3*d + 3*err := by omega

end E580.OH12

