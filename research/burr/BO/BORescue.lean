import BOAvoid
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y,A x y → ¬ A y x) {c b : ℕ}

include ori in
theorem rescue (S P U : Finset V) (ps : P.card ≤ c)
    (h : ∀ x ∈ S, b+c ≤ (out A S x).card)
    (J : Fin 2 → Finset V) (sub : ∀ z, J z ⊆ S)
    (j : Fin 2) (big : b+2 ≤ (J j).card)
    (pick : ∀ y ∈ J j, ∃ g : Fin 2 → V, Function.Injective g ∧ g j=y ∧ ∀ z, g z ∈ J z)
    (w : Fin b → Fin 2) (hb : 2≤b) (onto : Function.Surjective w) (hu : b+2≤U.card) :
    ∃ (g : Fin 2 → V) (l : Fin b → V) (v : V), Function.Injective g ∧
      (∀ z,g z ∈ J z) ∧ Seats A P g w l ∧ v ∈ U ∧ (∀ z,g z ≠ v) ∧ (∀ i,l i ≠ v) := by
  have exp : Expand (Thirteen.flip A) (b+0+c-1) 2 S := by
    apply seed A ori
    intro x hx
    have := h x hx
    have := liftOut A x S
    omega
  by_contra no
  have full (y) (hy : y ∈ J j) : U.card=b+2 ∧ y ∈ U ∧ ∀ v, A y v → v ∉ P → v ∈ U := by
    obtain ⟨g,gi,e,ok⟩ := pick y hy
    have size : (P ∪ univ.image g).card ≤ c+2+0 := by
      have := card_union_le P (univ.image g)
      have : (univ.image g).card ≤ 2 := card_image_le.trans (by simp)
      omega
    obtain ⟨l,li,la⟩ := privateLeaves A exp size g gi (fun z => sub z (ok z))
      (fun z => mem_union_right _ (mem_image_of_mem _ (mem_univ z))) w onto
    have bad : ∀ l, Seats A P g w l → ¬ ∃ v ∈ U, (∀ z,g z ≠ v) ∧ (∀ i,l i ≠ v) := by
      rintro l hl ⟨v,hv,dis,ext⟩
      exact no ⟨g,l,v,gi,ok,hl,hv,dis,ext⟩
    obtain ⟨eq,gu,closed⟩ := exchange A P U g w onto l ⟨li,la⟩ hu bad
    rw [← e]; exact ⟨eq,gu j,closed j⟩
  have ne := card_pos.mp (show 0 < (J j).card by omega)
  obtain ⟨y,hy⟩ := ne
  have eq := (full y hy).1
  have same : J j = U := eq_of_subset_of_card_le (fun x hx => (full x hx).2.1) (by omega)
  have load (x) (hx : x ∈ U) :
      b ≤ (U.filter (BurrP1.Batch.arc (⟨A⟩ : Digraph V) true x)).card := by
    have xj : x ∈ J j := same.symm ▸ hx
    have z := h x (sub j xj)
    have cover : out A S x ⊆ P ∪ U.filter (BurrP1.Batch.arc (⟨A⟩ : Digraph V) true x) := by
      intro v hv
      by_cases k : v ∈ P
      · exact mem_union_left _ k
      have edge := (mem_filter.mp hv).2
      exact mem_union_right _ (mem_filter.mpr ⟨(full x xj).2.2 v edge k,edge⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    omega
  have := BurrP1.Batch.LocalMove.pressure (⟨A⟩ : Digraph V) true ori U (show U.Nonempty from ⟨y,(full y hy).2.1⟩) load
  omega

#print axioms rescue
end BurrP1.Twin.Spine.Multi
