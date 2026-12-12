import Triple
import Choice
open Finset
namespace SumnerLowDegree.Triple
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

theorem bound (m a : ℕ) (big : 18*4373 ≤ m) (small : 4*a ≤ m+2) :
    3*m*m*(m-4373) < 4374*((m-4373-2*a+1)*((m/18+1)*(m/36+1))) := by
  have h : 4*m ≤ 9*(m-4373-2*a+1) := by omega
  have j : m ≤ 18*(m/18+1) := by omega
  have k : m ≤ 36*(m/36+1) := by omega
  have l := Nat.mul_le_mul h (Nat.mul_le_mul j k)
  have u := Nat.mul_lt_mul_of_pos_left (show m-4373<m by omega)
    (show 0<3*m*m from Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  apply lt_of_lt_of_le u
  rw [show 4*m*(m*m) = 4*(m*(m*m)) by ac_rfl,
    show 9*(m-4373-2*a+1)*(18*(m/18+1)*(36*(m/36+1))) =
    (9*18*36)*((m-4373-2*a+1)*((m/18+1)*(m/36+1))) by ac_rfl] at l
  rw [show 3*m*m*m=3*(m*(m*m)) by ac_rfl]
  omega

omit [DecidableEq V] in
theorem heavy {U : Finset V} (f : V → ℕ) (h t : ℕ)
    (cap : ∑ x ∈ U, f x < (t+1)*(h+1)) :
    (U.filter fun x => h < f x).card ≤ t := by
  let D := U.filter fun x => h < f x
  have a : ∑ x ∈ D, (h+1) ≤ ∑ x ∈ D, f x :=
    sum_le_sum fun x hx => (mem_filter.mp hx).2
  rw [sum_const,smul_eq_mul] at a
  have b : ∑ x ∈ D, f x ≤ ∑ x ∈ U, f x :=
    sum_le_sum_of_subset (filter_subset _ _)
  by_contra! big
  exact (not_lt_of_ge ((Nat.mul_le_mul_right (h+1) big).trans (a.trans b))) cap

def fail (P : Finset V) (r x y : V) : Prop :=
  (R r x ↔ R r y) ∧ ¬ ∃ z ∈ P, R z r ∧ R z x ∧ R z y

omit [DecidableEq V] in
theorem priced (T : Degrees.Tour R) {P : Finset V} {r x y : V} (nr : r ∉ P)
    (nx : x ∉ P) (ny : y ∉ P) (rx : r ≠ x) (ry : r ≠ y) (xy : x ≠ y)
    (e : fail R P r x y) : 1 ≤ cost R P r x y := by
  classical
  obtain ⟨same,no⟩ := e
  unfold cost mark
  by_cases a : R r x
  · rw [if_pos (show lone R P r x y from ⟨nr,a,same.mp a,no⟩)]
    omega
  have xr := (T.2 x r rx.symm).mpr a
  have yr := (T.2 y r ry.symm).mpr (mt same.mpr a)
  by_cases b : R x y
  · have q : lone R P x r y := ⟨nx,xr,b,by
      rintro ⟨z,h,i,j,k⟩; exact no ⟨z,h,j,i,k⟩⟩
    rw [if_pos q]
    omega
  have q : lone R P y r x := ⟨ny,yr,(T.2 y x xy.symm).mpr b,by
    rintro ⟨z,h,i,j,k⟩; exact no ⟨z,h,j,k,i⟩⟩
  rw [if_pos q]
  omega

theorem first (T : Degrees.Tour R) (S : Finset V) (a : ℕ)
    (big : 18*4373 ≤ S.card) (small : 4*a ≤ S.card+2) :
    ∃ P ⊆ S, P.card=4373 ∧ ∃ U ⊆ S \ P, 2*a ≤ U.card ∧ ∀ r ∈ U,
      ∑ x ∈ S, ∑ y ∈ S, cost R P r x y < (S.card/18+1)*(S.card/36+1) := by
  classical
  obtain ⟨P,ps,pc,cap⟩ := reserve R T S 4373 (by omega)
  let f := fun r => ∑ x ∈ S, ∑ y ∈ S, cost R P r x y
  let t := (S.card/18+1)*(S.card/36+1)
  let L := S.filter fun r => t ≤ f r
  have low : L.card ≤ S.card-4373-2*a := by
    by_contra! h
    have i : ∑ _r ∈ L, t ≤ ∑ r ∈ L, f r := sum_le_sum fun r hr => (mem_filter.mp hr).2
    rw [sum_const,smul_eq_mul] at i
    have j : ∑ r ∈ L, f r ≤ ∑ r ∈ S, f r := sum_le_sum_of_subset (filter_subset _ _)
    exact (not_lt_of_ge ((Nat.mul_le_mul_left 4374
      ((Nat.mul_le_mul_right t h).trans (i.trans j))).trans cap)) (bound S.card a big small)
  refine ⟨P,ps,pc,(S \ P) \ L,sdiff_subset,?_,?_⟩
  · have := diff_room (S \ P) L
    rw [card_sdiff_of_subset ps] at this
    omega
  intro r hr
  have s := mem_sdiff.mp hr
  exact lt_of_not_ge fun e => s.2 (mem_filter.mpr ⟨(mem_sdiff.mp s.1).1,e⟩)

#print axioms bound
#print axioms heavy
#print axioms priced
#print axioms first
end SumnerLowDegree.Triple
