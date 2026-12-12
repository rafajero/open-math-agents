import Early
open Finset
namespace SumnerLowDegree.Terminal
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

-- Adapted from R24186/DegreeSum, with the current tournament interface.
theorem low (T : Tour R) (S : Finset V) (k : ℕ) :
    (S.filter fun v => (out R S v).card ≤ k).card ≤ 2*k+1 := by
  let L := S.filter fun v => (out R S v).card ≤ k
  change L.card ≤ _
  have bal : (∑ v ∈ L, (out R L v).card) = ∑ v ∈ L, (inc R L v).card := by
    simp only [out,inc,card_filter]
    exact sum_comm
  have eq : L.card * (L.card-1) = 2 * (∑ v ∈ L, (out R L v).card) := by
    rw [two_mul,bal] 
    conv_rhs => lhs; rw [← bal]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ L, (L.card - 1) := by simp
      _ = _ := by
        apply sum_congr rfl
        intro v hv
        have := Degrees.split R T hv
        omega
  have cap : (∑ v ∈ L, (out R L v).card) ≤ L.card*k := by
    calc
      _ ≤ ∑ _v ∈ L, k := by
        apply sum_le_sum
        intro v hv
        apply le_trans _ (mem_filter.mp hv).2
        exact card_le_card (filter_subset_filter _ (filter_subset _ _))
      _ = _ := by simp
  by_contra! h
  have lt := Nat.mul_lt_mul_of_pos_left (show 2*k < L.card-1 by omega)
    (show 0 < L.card by omega)
  rw [eq, mul_left_comm] at lt
  omega

theorem reserved_arc (T : Tour R) {F W : Finset V} {p q : ℕ}
    (sub : W ⊆ F) (hw : 2*q < W.card) (hq : 1 ≤ q)
    (room : 3*p+2*q < F.card) :
    ∃ x ∈ W, ∃ t ∈ F, R x t ∧ p+1 ≤ (inc R F t).card ∧ q ≤ (out R F t).card := by
  let A := F.filter fun v => (inc R F v).card ≤ p
  let L := F.filter fun v => (out R F v).card ≤ q-1
  let B := F \ (A ∪ L)
  have a : A.card ≤ 2*p+1 := low (fun x y => R y x) (Reversal.reverseTour R T) F p
  have l : L.card ≤ 2*(q-1)+1 := low R T F (q-1)
  have big : p < B.card := by
    have e : F.card ≤ B.card + (A ∪ L).card := card_le_card_sdiff_add_card
    have u := card_union_le A L
    -- B is the complement in F
    omega
  by_contra! fail
  have no : ∀ x ∈ W, ∀ t ∈ B, ¬ R x t := by
    intro x hx t ht edge
    obtain ⟨tf,tn⟩ := mem_sdiff.mp ht
    have e := fail x hx t tf edge
    apply tn
    by_cases i : (inc R F t).card ≤ p
    · exact mem_union_left _ (mem_filter.mpr ⟨tf,i⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨tf,by have := e (by omega); omega⟩)
  have one : (W ∩ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xw,xb⟩ := mem_inter.mp hx
    obtain ⟨yw,yb⟩ := mem_inter.mp hy
    by_contra ne
    exact no x xw y yb ((T.2 x y ne).mpr (no y yw x xb))
  have cov : W ⊆ W ∩ B ∪ L := by
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    have bi : B ⊆ inc R F x := by
      intro y hy
      exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1, (T.2 y x (by rintro rfl; contradiction)).mpr
        (no x hx y hy)⟩
    have hi := card_le_card bi
    apply mem_union_right
    by_contra xl
    exact h (mem_sdiff.mpr ⟨sub hx, fun e => (mem_union.mp e).elim
      (fun xa => by have := (mem_filter.mp xa).2; omega) xl⟩)
  have := (card_le_card cov).trans (card_union_le _ _)
  omega

#print axioms low
#print axioms reserved_arc
end SumnerLowDegree.Terminal
