import BOEPaint
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c t b d m : ℕ}

/-- Sum of a requested index and its tail multiplicity.
    Only requested indices enter the condition. -/
def Gates (a : Fin t → Fin c) : Prop :=
  ∀ z, (univ.filter fun w => (a z).val ≤ (a w).val).card + (a z).val ≤ allowance t

theorem ofFront (a : Fin t → Fin c) (front : Front a) : Gates a := by
  intro z
  exact (front (a z)).trans (by unfold allowance;omega)

theorem ofDistinct (a : Fin t → Fin c) (sparse : Function.Injective a)
    (span : ∀ z, (a z).val < allowance t) : Gates a := by
  intro z
  let S := univ.filter fun w => (a z).val ≤ (a w).val
  have sub : S.image (Fin.val ∘ a) ⊆ Ico (a z).val (allowance t) := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    exact mem_Ico.mpr ⟨(mem_filter.mp hw).2,span w⟩
  have := card_le_card sub
  rw [card_image_of_injective _ (Fin.val_injective.comp sparse),Nat.card_Ico] at this
  have := span z
  change S.card + _ ≤ _
  omega

theorem first (a : Fin t → Fin c) (u : Fin d → Fin c) (early : Gates a)
    (J : Finset (Branch t d)) (ne : J.Nonempty) (absent : ∀ j : Fin d, Sum.inr j ∉ J) :
    ∃ v : Fin t, Sum.inl v ∈ J ∧ J.card + (a v).val ≤ allowance t := by
  obtain ⟨z,hz,low⟩ := J.exists_min_image (fun z => (Sum.elim a u z).val) ne
  rcases z with v|j
  · refine ⟨v,hz,?_⟩
    let S := univ.filter fun w => (a v).val ≤ (a w).val
    have sub : J ⊆ S.image (Sum.inl : Fin t → Branch t d) := by
      rintro (w|w) h
      · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,low _ h⟩)
      exact (absent w h).elim
    exact (Nat.add_le_add_right ((card_le_card sub).trans card_image_le) _).trans (early v)
  exact (absent j hz).elim

set_option maxHeartbeats 1300000 in
include ori in
theorem assign (Z F : Finset V) (a : Fin t → Fin c) (u : Fin d → Fin c)
    (early : Gates a) (room : c+t+d ≤ m+2)
    (high : ∀ x ∈ Z \ F, m < (inc A univ x).card)
    (paved : SpinePath A (Z \ F) (load A F) (allowance t) c) :
    Chosen A F a u := by
  obtain ⟨p,pi,safe,path⟩ := paved
  let L := fun z : Branch t d => inc A (Sum.elim (fun _ => F) (fun _ => univ) z)
      (p (Sum.elim a u z)) \ univ.image p
  refine pickSlots A F a u p pi path L (fun _ => sdiff_subset_sdiff
    (filter_subset_filter _ (subset_univ _)) Subset.rfl)
    (fun _ => sdiff_subset.trans (filter_subset _ _)) ?_
  intro J ne
  by_cases direct : ∃ j : Fin d, Sum.inr j ∈ J
  · obtain ⟨j,hj⟩ := direct
    refine ⟨.inr j,hj,?_⟩
    have s := high _ (safe (u j)).1
    have := outside A ori univ p (u j)
    have all : J.card ≤ t+d := by simpa [Branch] using card_le_univ J
    change J.card ≤ (inc A univ (p (u j)) \ univ.image p).card
    omega
  push Not at direct
  obtain ⟨v,hv,upper⟩ := first a u early J ne direct
  refine ⟨.inl v,hv,?_⟩
  have lower : allowance t ≤ (inc A F (p (a v))).card+(a v).val := (safe _).2
  have sub : inc A F (p (a v)) ⊆ L (.inl v) := by
    intro y hy
    refine mem_sdiff.mpr ⟨hy,?_⟩
    intro e
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact (mem_sdiff.mp (safe i).1).2 (mem_filter.mp hy).1
  exact le_trans (by omega) (card_le_card sub)

include ori in
theorem outer (Z F : Finset V) (a : Fin t → Fin c) (u : Fin d → Fin c)
    (hc : 0<c) (ht : 0<t) (early : Gates a) (sz : m+2=c+t+d+b)
    (thin : ∀ x ∉ F, (out A univ x \ F).card ≤ b+d+c-1 ∧
      (out A univ x).card ≤ b+d+c-1 + (t-1)/2)
    (high : ∀ x ∈ Z \ F, m < (inc A univ x).card)
    (bad : ¬ Density.colours A Z (2*m+1))
    (pal : Density.colours A F (2*(c+t+d)-3)) (short : c-1≤2*b) : Chosen A F a u := by
  exact assign A ori Z F a u early (by omega) high (route A ori Z F hc ht sz thin bad pal (by omega))

#print axioms ofFront
#print axioms ofDistinct
#print axioms first
#print axioms assign
#print axioms outer
end BurrP1.Twin.Spine.Multi
