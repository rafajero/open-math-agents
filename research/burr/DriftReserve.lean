import DriftCut
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

-- Remove the reserved vertices only as tails of arcs. The trace is
-- disjoint from them, and the remaining pivot leaves avoid them.
def clearOf (A : V → V → Prop) (U : Finset V) (x y : V) := A x y ∧ x ∉ U

set_option maxHeartbeats 1800000 in
theorem after (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (K : Fin n) (g : Fin n → V) (f : V → ℕ)
    (budget : K.val+1+a+(l+t)=m+2)
    (pos : 2 ≤ K.val)
    (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (q : ℕ) (cnt : 2*m+1 ≤ 2*(inc A (pool f q) (g K)).card+q)
    (U : Finset V) (small : 2*(U ∩ pool f q).card+q ≤ 2*t+4*K.val-3) :
    a+l ≤ (inc (clearOf A U) univ (g K) \ Arm.prefixSet K g).card+(2*K.val-2) := by
  let S := univ.filter fun i : Fin n => i.val < K.val-1
  let M := inc (clearOf A U) univ (g K) \ Arm.prefixSet K g
  let W := U ∩ pool f q
  have sub : inc A (pool f q) (g K) ⊆ M ∪ (W ∪ S.image g) := by
    intro x hx
    obtain ⟨inP,arc⟩ := mem_filter.mp hx
    by_cases mem : x ∈ U
    · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨mem,inP⟩))
    by_cases pre : x ∈ Arm.prefixSet K g
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp pre
      have ne : i ≠ K := fun e => by subst i;exact ori _ _ arc arc
      have l0 := lt_of_le_of_ne (mem_filter.mp hi).2 (fun e => ne (Fin.ext e))
      have lt : i.val < K.val-1 := by
        by_contra bad
        exact ori _ _ arc (path _ _ (by omega))
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arc,mem⟩,pre⟩)
  have hs : S.image Fin.val ⊆ range (K.val-1) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (mem_filter.mp hi).2
  have bs := card_le_card hs
  rw [card_image_of_injective _ Fin.val_injective,card_range] at bs
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le W (S.image g)
  have := (show (S.image g).card ≤ K.val-1 from card_image_le.trans bs)
  change 2*W.card+q ≤ 2*t+4*K.val-3 at small
  change a+l ≤ M.card+(2*K.val-2)
  omega
#print axioms after

end BurrP1.Twin.Spine.Drift
