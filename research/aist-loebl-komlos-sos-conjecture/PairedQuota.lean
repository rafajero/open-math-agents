/- Erdős 580. OH15, Rafael Jerônimo de Lima e Silva with Codex.
The common-matching viewpoint is from OH14. The mixed allocation uses
the two-orientation observation of rev15. Only finite Hall results. -/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace E580.OH15
open Finset

variable {I Q H L : Type*} [DecidableEq H]

/-- Tickets sharing a quota may point to different lists. Single lists need
only pay for the number of quotas, paired unions for the total demand. -/
theorem quotaSlack [Fintype I] [DecidableEq Q] (q : I → Q) (S : I → Finset H) (t : ℕ)
    (single : ∀ i, (univ.image q).card + t ≤ (S i).card)
    (joint : ∀ i j, i ≠ j → q i = q j → Fintype.card I + t ≤ (S i ∪ S j).card)
    (A : Finset I) (ha : A.Nonempty) : A.card + t ≤ (A.biUnion S).card := by
  classical
  have sub : ∀ i ∈ A, S i ⊆ A.biUnion S := fun i hi _ hb =>
    mem_biUnion.mpr ⟨i,hi,hb⟩
  by_cases h : Set.InjOn q (A : Set I)
  · obtain ⟨i,hi⟩ := ha
    have bound := card_le_card (image_mono (f := q) (subset_univ A))
    rw [card_image_of_injOn h] at bound
    exact (Nat.add_le_add_right bound t).trans ((single i).trans (card_le_card (sub i hi)))
  · unfold Set.InjOn at h
    push Not at h
    obtain ⟨i,hi,j,hj,e,n⟩ := h
    exact (Nat.add_le_add_right (card_le_univ A) t).trans
      ((joint i j n e).trans (card_le_card (union_subset (sub i hi) (sub j hj))))

/-- The same quotas survive arbitrary common deletions. -/
theorem quotaRepresentatives [Fintype I] [DecidableEq Q] (q : I → Q)
    (S : I → Finset H) (t : ℕ)
    (single : ∀ i, (univ.image q).card + t ≤ (S i).card)
    (joint : ∀ i j, i ≠ j → q i = q j → Fintype.card I + t ≤ (S i ∪ S j).card)
    (F : Finset H) (cost : F.card ≤ t) :
    ∃ f : I → H, Function.Injective f ∧ ∀ i, f i ∈ S i \ F := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i => S i \ F)).mp
  intro A
  rcases eq_empty_or_nonempty A with he | h
  · simp [he]
  · have sub : A.biUnion S ⊆ A.biUnion (fun i => S i \ F) ∪ F := by
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      by_cases g : x ∈ F
      · exact mem_union_right _ g
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hx,g⟩⟩)
    have := (quotaSlack q S t single joint A h).trans ((card_le_card sub).trans (card_union_le _ _))
    omega

variable [DecidableEq L] [Fintype L]

/-- Specifying one edge of a regular bipartite graph preserves Hall. -/
theorem extendEdge (B : H → Finset L) (D : L → Finset H) (m : ℕ)
    (symm : ∀ x z, z ∈ B x ↔ x ∈ D z)
    (left : ∀ x, (B x).card = m) (right : ∀ z, (D z).card = m)
    (y : H) (z : L) (e : y ∈ D z) :
    ∃ M : L → H, Function.Injective M ∧ (∀ w, M w ∈ D w) ∧ M z = y := by
  let R := fun w => if w = z then ({y} : Finset H) else (D w).erase y
  have hall : ∀ T : Finset L, z ∉ T → T.card ≤ (T.biUnion R).card := by
    intro T hz
    let U := T.biUnion R
    have ny : y ∉ U := by
      intro h
      obtain ⟨w,hw,hy⟩ := mem_biUnion.mp h
      have ne : w ≠ z := by rintro rfl; exact hz hw
      simp [R, ne] at hy
    have cols : ∀ w ∈ T, (insert y U) ∩ D w = D w := by
      intro w hw
      apply inter_eq_right.mpr
      intro x hx
      by_cases eq : x = y
      · exact mem_insert.mpr (Or.inl eq)
      · have ne : w ≠ z := by rintro rfl; exact hz hw
        apply mem_insert.mpr
        right
        exact mem_biUnion.mpr ⟨w,hw,by simpa [R,ne] using mem_erase.mpr ⟨eq,hx⟩⟩
    have cnt (X : Finset H) (w : L) :
        ((X ∩ D w).card) = ∑ x ∈ X, if x ∈ D w then 1 else (0 : ℕ) := by
      rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]
      congr 1
    have cnt' (x : H) :
        (∑ w ∈ T, if x ∈ D w then 1 else (0 : ℕ)) = (T ∩ B x).card := by
      simp_rw [← symm x]
      rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]
      congr 1
    have lt : (T ∩ B y).card < m := by
      rw [← left y]
      apply card_lt_card
      exact (ssubset_iff_of_subset inter_subset_right).mpr
        ⟨z,(symm y z).mpr e, fun h => hz (mem_inter.mp h).1⟩
    have bound : ∑ x ∈ U, (T ∩ B x).card ≤ U.card * m := by
      calc
        _ ≤ ∑ _x ∈ U, m := sum_le_sum fun x _ =>
          (card_le_card inter_subset_right).trans (left x).le
        _ = _ := sum_const_nat (by intros; rfl)
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := m)
    calc
      T.card * m = ∑ w ∈ T, ((insert y U) ∩ D w).card :=
        (sum_const_nat (fun w hw => by rw [cols w hw, right])).symm
      _ = ∑ x ∈ insert y U, (T ∩ B x).card := by
        simp_rw [cnt]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => cnt' x
      _ < U.card.succ * m := by rw [sum_insert ny, Nat.succ_mul]; omega
  have sat : ∃ M : L → H, Function.Injective M ∧ ∀ w, M w ∈ R w := by
    apply (all_card_le_biUnion_card_iff_existsInjective' R).mp
    intro S
    by_cases hz : z ∈ S
    · have h := hall (S.erase z) (notMem_erase _ _)
      have sub : (S.erase z).biUnion R ⊆ (S.biUnion R).erase y := by
        intro x hx
        obtain ⟨w,hw,hx⟩ := mem_biUnion.mp hx
        obtain ⟨n,hw⟩ := mem_erase.mp hw
        refine mem_erase.mpr ⟨?_,mem_biUnion.mpr ⟨w,hw,hx⟩⟩
        exact (mem_erase.mp (show x ∈ (D w).erase y by simpa [R,n] using hx)).1
      have hy : y ∈ S.biUnion R := mem_biUnion.mpr ⟨z,hz,by simp [R]⟩
      have := h.trans (card_le_card sub)
      have := card_erase_add_one hz
      have := card_erase_add_one hy
      omega
    · exact hall S hz
  obtain ⟨M,inj,mem⟩ := sat
  have hz : M z = y := by simpa [R] using mem z
  refine ⟨M,inj,fun w => ?_,hz⟩
  by_cases h : w = z
  · rw [h,hz]; exact e
  · exact (mem_erase.mp (show M w ∈ (D w).erase y by simpa [R,h] using mem w)).2

/-- A tight union for every admissible matching is equivalent to every
low neighborhood forming a clique. The center itself is not a resource. -/
theorem tiesIffCliques (A : H → Finset H) (B : H → Finset L) (D : L → Finset H)
    (m : ℕ) (symm : ∀ x z, z ∈ B x ↔ x ∈ D z)
    (left : ∀ x, (B x).card = m) (right : ∀ z, (D z).card = m)
    (loopless : ∀ x, x ∉ A x) :
    (∀ M : L → H, Function.Injective M → (∀ w, M w ∈ D w) →
      ∀ x, ((A x ∪ (B x).image M).erase x).card = (A x).card) ↔
    (∀ z, ∀ x ∈ D z, ∀ y ∈ D z, y ≠ x → y ∈ A x) := by
  have sub (x : H) (M : L → H) : A x ⊆ (A x ∪ (B x).image M).erase x :=
    subset_erase.mpr ⟨subset_union_left, loopless x⟩
  constructor
  · intro h z x hx y hy ne
    obtain ⟨M,inj,mem,eq⟩ := extendEdge B D m symm left right y z hy
    have same := eq_of_subset_of_card_le (sub x M) (h M inj mem x).le
    have hmem : y ∈ (A x ∪ (B x).image M).erase x :=
      mem_erase.mpr ⟨ne,mem_union_right _ (mem_image.mpr ⟨z,(symm x z).mpr hx,eq⟩)⟩
    rw [same]
    exact hmem
  · intro h M _ mem x
    apply congrArg Finset.card
    apply Subset.antisymm _ (sub x M)
    intro y hy
    obtain ⟨ne,hmem⟩ := mem_erase.mp hy
    rcases mem_union.mp hmem with g | g
    · exact g
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp g
      exact h z x ((symm x z).mp hz) _ (mem z) ne

end E580.OH15
