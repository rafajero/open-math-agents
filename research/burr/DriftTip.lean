import DriftShort
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {a c n d l t s m j : ℕ}

-- The last allowed new fork that points to w frees the tip leaves.
-- The shorter it moves, the more positions above it must miss w.
set_option maxHeartbeats 1800000 in
theorem lastHit (A : V → V → Prop) [DecidableRel A] (r : Fin c) (p : Fin c → V)
    (w : V) (edge : A (p r) w) (L : ℕ) (lim : r.val+L<c) :
    ∃ i, r.val ≤ i.val ∧ i.val ≤ r.val+L ∧ A (p i) w ∧
      (inc A univ w).card + L ≤ c + (inc A univ w \ univ.image p).card +
        (inc A univ w ∩ (univ.filter fun z : Fin c => z.val+r.val < i.val).image p).card := by
  let S := univ.filter fun i => i.val ≤ r.val+L ∧ A (p i) w
  have hit : r ∈ S := mem_filter.mpr ⟨mem_univ _,by omega,edge⟩
  obtain ⟨i,hi,mx⟩ := S.exists_max_image Fin.val ⟨r,hit⟩
  obtain ⟨le,e⟩ := (mem_filter.mp hi).2
  have low := mx _ hit
  refine ⟨i,low,le,e,?_⟩
  let M := univ.filter fun z : Fin c => i.val ≤ z.val+r.val ∧ z.val ≤ i.val
  let U := univ.filter fun z : Fin c => r.val+L < z.val
  let I := inc A univ w
  let T := I ∩ (univ.filter fun z : Fin c => z.val+r.val < i.val).image p
  have mid : M.image Fin.val ⊆ Ico (i.val-r.val) (i.val+1) := by
    intro v h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have := (mem_filter.mp hz).2
    exact mem_Ico.mpr (by omega)
  have post : U.image Fin.val ⊆ Ico (r.val+L+1) c := by
    intro v h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_Ico.mpr ⟨(mem_filter.mp hz).2,z.isLt⟩
  have b := card_le_card mid
  have q := card_le_card post
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at b q
  have sub : I ∩ univ.image p ⊆ T ∪ (M ∪ U).image p := by
    intro v h
    obtain ⟨hv,mem⟩ := mem_inter.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    by_cases small : z.val+r.val < i.val
    · exact mem_union_left _ (mem_inter.mpr ⟨hv,mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,small⟩,rfl⟩⟩)
    refine mem_union_right _ (mem_image.mpr ⟨z,?_,rfl⟩)
    by_cases top : r.val+L < z.val
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,top⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hz,by omega,mx z
      (mem_filter.mpr ⟨hz,by omega,(mem_filter.mp hv).2⟩)⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := (show ((M ∪ U).image p).card ≤ M.card+U.card from card_image_le.trans (card_union_le _ _))
  have := card_sdiff_add_card_inter I (univ.image p)
  change I.card+L ≤ c+(I \ univ.image p).card+T.card
  omega
#print axioms lastHit

theorem tipStock (A : V → V → Prop) [DecidableRel A] (f : V → ℕ)
    (ok : Wide.Stage A m s f) (w : V) (pos : 0 < f w) (cap : f w < 2*j)
    (budget : c+d=m+2) : c+d ≤ (inc A univ w).card+j := by
  obtain ⟨u,_,lt,sz⟩ := ok.safe w pos
  have := card_le_card (show inc A (pool f u) w ⊆ inc A univ w from
    filter_subset_filter _ (subset_univ _))
  omega
#print axioms tipStock
end BurrP1.Twin.Spine.Drift
