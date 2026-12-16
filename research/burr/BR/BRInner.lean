import BOSix
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000
include ori in
theorem inside (F : Finset V) (a : Fin t → Fin c) (hc : 0<c)
    (pos : ∀ z,(a z).val ≤ 2*b+2+s)
    (bad : ¬ Density.colours A F (c+2*(t+b)+s)) :
    Ready A F b a hc := by
  let R := fun x y : ↥F => A x.val y.val
  have chi := restrictedChi A ori F (by omega) bad
  obtain ⟨p,pi,path,slots⟩ := anyPath R (fun x y => ori x.val y.val) hc (by omega) chi
  let L (i : Fin c) := inc R univ (p i) \ univ.image p
  have cap (i : Fin c) : c+2*(t+b)+s+1 ≤ 2*(L i).card+c+i.val := slots i
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion (L ∘ a)).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have ct : J.card ≤ t := by simpa using card_le_univ J
      have sz : J.card ≤ (L (a z)).card := by
        have := cap (a z); have := pos z; omega
      exact sz.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' (L ∘ a)).mp hall
  let P := fun i => (p i).val
  refine ⟨P,fun z => (g z).val, ?_, ?_, ?_, path, ?_, fun z => (g z).property,?_⟩
  · intro i j eq;exact pi (Subtype.ext eq)
  · intro z w eq;exact gi (Subtype.ext eq)
  · intro i z eq;exact (mem_sdiff.mp (gl z)).2 (mem_image.mpr ⟨_,mem_univ i,Subtype.ext eq⟩)
  · intro z;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  let o : Fin c := ⟨0,hc⟩
  have big : t+b+1 ≤ (L o).card := by
    have := cap o; have : o.val=0 := rfl; omega
  apply big.trans
  rw [← card_image_of_injective (L o) (Subtype.val_injective (p:=fun x => x∈F))]
  apply card_le_card
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨mem,off⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2⟩,?_⟩
  intro inj
  obtain ⟨i,_,e⟩ := mem_image.mp inj
  exact off (mem_image.mpr ⟨i,mem_univ _,Subtype.ext e⟩)
#print axioms inside

end BurrP1.Twin.Spine.Multi.Seven
