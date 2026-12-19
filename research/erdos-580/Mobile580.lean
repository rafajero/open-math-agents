import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite

/- Erdős 580 P02.1-D. Rafael Jerônimo de Lima e Silva and Codex.
   Conditional Hall and blocked-neighborhood lemmas only. -/
open Finset
namespace E580.Mobile
variable {V I : Type} [Finite I] [DecidableEq V]

theorem avoid (S : I → Finset V) (B : Finset V) :
    (∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ S i \ B) ↔
    ∀ J : Finset I, J.card + ((J.biUnion S) ∩ B).card ≤ (J.biUnion S).card := by
  classical
  rw [← all_card_le_biUnion_card_iff_existsInjective' (fun i => S i \ B)]
  have h (J : Finset I) : J.biUnion (fun i => S i \ B) = (J.biUnion S) \ B := by
    ext x
    simp only [mem_biUnion, mem_sdiff]
    grind
  simp_rw [h]
  exact forall_congr' fun J => by
    have t := card_sdiff_add_card_inter (J.biUnion S) B
    omega

theorem tight (S : I → Finset V) (y : V) (base : ∀ J : Finset I, J.card ≤ (J.biUnion S).card) :
    (¬ ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ S i \ {y}) ↔
    ∃ J : Finset I, J.card = (J.biUnion S).card ∧ y ∈ J.biUnion S := by
  classical
  rw [avoid]
  push Not
  apply exists_congr
  intro J
  have := base J
  by_cases h : y ∈ J.biUnion S
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h),card_singleton]
    simp only [h, and_true]; omega
  · have e : J.biUnion S ∩ {y} = ∅ := by ext a; simp; grind
    rw [e,card_empty]
    grind

theorem release (N : V → Finset V) (U W Z : Finset V)
    (p : ∀ x ∈ Z, N x ⊆ U) :
    Z.filter (fun x => N x ⊆ W) = Z \ (Z.filter fun x => (N x ∩ (U \ W)).Nonempty) := by
  classical
  ext x
  simp only [mem_sdiff,mem_filter,Finset.Nonempty,mem_inter,Finset.subset_iff] at *
  grind

theorem onlyExit {N U : Finset V} {y : V} (h : N \ U ⊆ {y}) :
    N ⊆ insert y U := by
  intro t ht
  by_cases k : t ∈ U
  · exact mem_insert_of_mem k
  · exact mem_insert.mpr (.inl (mem_singleton.mp (h (mem_sdiff.mpr ⟨ht,k⟩))))

theorem residual {N Z L : Finset V} {K r : ℕ} (n : N ⊆ L) (z : Z ⊆ L)
    (cap : L.card ≤ K) (deg : K ≤ N.card + r) :
    Z.card ≤ r + (Z ∩ N).card := by
  have t := card_union_add_card_inter Z N
  have h := card_le_card (union_subset z n)
  omega
end E580.Mobile
