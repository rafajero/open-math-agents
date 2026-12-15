import BOJoin
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y,A x y → ¬ A y x) {c b : ℕ}

omit [Fintype V] [DecidableRel A] in
theorem escape (U : Finset V) (g : Fin 2 → V) (l : Fin b → V)
    (hu : b+2 ≤ U.card) (no : ¬ ∃ v ∈ U, (∀ j,g j ≠ v) ∧ (∀ i,l i ≠ v)) :
    U.card=b+2 ∧ (∀ j,g j ∈ U) ∧ (∀ i,l i ∈ U) := by
  let R := univ.image g ∪ univ.image l
  have sub : U ⊆ R := by
    intro x hx
    by_contra nx
    exact no ⟨x,hx,fun j e => nx (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,e⟩)),
      fun i e => nx (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,e⟩))⟩
  have sz : R.card ≤ b+2 := by
    have h := card_union_le (univ.image g) (univ.image l)
    have ga : (univ.image g).card ≤ 2 := card_image_le.trans (by simp)
    have la : (univ.image l).card ≤ b := card_image_le.trans (by simp)
    unfold R;omega
  have e := eq_of_subset_of_card_le sub (sz.trans hu)
  exact ⟨le_antisymm ((card_le_card sub).trans sz) hu,
    fun j => e.symm ▸ (show g j ∈ R from mem_union_left _ (mem_image_of_mem _ (mem_univ _))),
    fun i => e.symm ▸ (show l i ∈ R from mem_union_right _ (mem_image_of_mem _ (mem_univ _)))⟩

def Seats (P : Finset V) (g : Fin 2 → V) (w : Fin b → Fin 2) (l : Fin b → V) :=
  Function.Injective l ∧ ∀ i, l i ∉ P ∪ univ.image g ∧ A (g (w i)) (l i)

omit [Fintype V] [DecidableRel A] in
theorem exchange (P U : Finset V) (g : Fin 2 → V) (w : Fin b → Fin 2)
    (onto : Function.Surjective w) (l : Fin b → V) (ok : Seats A P g w l)
    (hu : b+2 ≤ U.card)
    (no : ∀ l, Seats A P g w l → ¬ ∃ v ∈ U, (∀ j,g j ≠ v) ∧ (∀ i,l i ≠ v)) :
    U.card=b+2 ∧ (∀ j,g j ∈ U) ∧ ∀ j v, A (g j) v → v ∉ P → v ∈ U := by
  obtain ⟨eq,gu,lu⟩ := escape U g l hu (no l ok)
  refine ⟨eq,gu,?_⟩
  intro j v av vp
  by_contra vu
  obtain ⟨i,eqi⟩ := onto j
  let k := fun z => if z=i then v else l z
  have ok' : Seats A P g w k := by
    constructor
    · intro x y e
      have ne (a : Fin b) : v ≠ l a := fun h => vu (h.symm ▸ lu a)
      unfold k at e
      split_ifs at e <;> first | exact ok.1 e | grind
    intro z
    by_cases ez : z=i
    · subst z
      simp only [k,if_pos rfl,eqi]
      refine ⟨fun h => ?_,av⟩
      obtain h|h := mem_union.mp h
      · exact vp h
      obtain ⟨r,_,er⟩ := mem_image.mp h
      exact vu (er ▸ gu r)
    simpa [k,ez] using ok.2 z
  exact vu (by simpa [k] using (escape U g k hu (no k ok')).2.2 i)

#print axioms escape
#print axioms exchange
end BurrP1.Twin.Spine.Multi
