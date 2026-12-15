import BOInner
import BOFund
/- BO. Reuse the one-path Hall construction of BOInner at a smaller
   chromatic threshold for early requests. -/
namespace BurrP1.Twin.Spine.Multi
open Thirteen SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c t d b m : ℕ}

/-- A request pays for its position and twice the number of requests
at that position and all later ones. Both types of request count. -/
def Band (m : ℕ) (a : Fin t → Fin c) (u : Fin d → Fin c) :=
  ∀ z : Branch t d, c + (Sum.elim a u z).val +
    2*(univ.filter fun w => (Sum.elim a u z).val ≤ (Sum.elim a u w).val).card ≤ 2*m+3

theorem bandOfMax (a : Fin t → Fin c) (u : Fin d → Fin c)
    (maxi : ∀ z : Branch t d, c+(Sum.elim a u z).val+2*(t+d)≤2*m+3) :
    Band m a u := by
  intro z
  let S := univ.filter fun w => (Sum.elim a u z).val ≤ (Sum.elim a u w).val
  have cap : S.card ≤ t+d := by simpa [Branch] using card_le_univ S
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _).trans (maxi z)

include ori in
omit [Fintype V] in
theorem earlyInside (F : Finset V) (a : Fin t → Fin c) (u : Fin d → Fin c)
    (hc : 0<c) (room : c≤2*m+2) (band : Band m a u)
    (bad : ¬ Density.colours A F (2*m+1)) :
    Chosen A F a u := by
  let R := fun x y : ↥F => A x.val y.val
  have chi := restrictedChi A ori F (by omega) bad
  rw [show 2*m+1+1=2*m+2 by omega] at chi
  obtain ⟨p,pi,path,slots⟩ := chargedPath R (fun x y => ori x.val y.val) hc room chi
  let idx := Sum.elim a u
  let L := fun z : Branch t d => inc R univ (p (idx z)) \ univ.image p
  have hall (J : Finset (Branch t d)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,first⟩ := J.exists_min_image (fun z => (idx z).val) ne
      let S := univ.filter fun w => (idx z).val ≤ (idx w).val
      have ct : J.card ≤ S.card := card_le_card (fun w hw => mem_filter.mpr ⟨mem_univ _,first w hw⟩)
      have fee : c + (idx z).val + 2*S.card ≤ 2*m+3 := band z
      have sz : J.card ≤ (L z).card := by
        have slots' : 2*m+2 ≤ 2*(L z).card+c+(idx z).val := slots (idx z)
        omega
      exact sz.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  refine ⟨fun i => (p i).val, fun z => (g z).val, ?_, ?_, ?_, path, ?_, ?_⟩
  · intro i j eq;exact pi (Subtype.ext eq)
  · intro z w eq;exact gi (Subtype.ext eq)
  · intro i z eq;exact (mem_sdiff.mp (gl z)).2 (mem_image.mpr ⟨_,mem_univ i,Subtype.ext eq⟩)
  · intro z;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  · intro z;exact (g (.inl z)).property
#print axioms bandOfMax
#print axioms earlyInside
end BurrP1.Twin.Spine.Multi
