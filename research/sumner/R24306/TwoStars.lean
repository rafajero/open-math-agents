import Sharp
namespace SumnerLowDegree.TwoStars
open Degrees Finset
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem two_lists (A B : Finset V) (q : ℕ)
    (a : q ≤ A.card) (b : q ≤ B.card) (ab : 2*q ≤ (A ∪ B).card) :
    ∃ C ⊆ A, ∃ D ⊆ B, C.card=q ∧ D.card=q ∧ Disjoint C D := by
  by_cases k : q ≤ (A \ B).card
  · obtain ⟨C,hC,c⟩ := exists_subset_card_eq k
    obtain ⟨D,hD,d⟩ := exists_subset_card_eq b
    exact ⟨C,hC.trans sdiff_subset,D,hD,c,d,sdiff_disjoint.mono hC hD⟩
  obtain ⟨C,sub,hC,c⟩ := exists_subsuperset_card_eq (show A \ B ⊆ A from sdiff_subset)
    (by omega : (A \ B).card ≤ q) a
  have eq : C ∪ B = A ∪ B := by
    refine Subset.antisymm (union_subset_union hC (Subset.refl _)) ?_
    intro x hx
    by_cases xb : x ∈ B
    · exact mem_union_right _ xb
    exact mem_union_left _ (sub (mem_sdiff.mpr ⟨(mem_union.mp hx).resolve_right xb,xb⟩))
  have room : q ≤ (B \ C).card := by
    have union := card_union_add_card_inter C B
    have diff := card_sdiff_add_card_inter B C
    rw [eq,inter_comm C B] at union
    omega
  obtain ⟨D,hD,d⟩ := exists_subset_card_eq room
  exact ⟨C,hC,D,hD.trans sdiff_subset,c,d,disjoint_sdiff.mono_right hD⟩

theorem realize (T : Tour R) (W : Finset V) (q : ℕ) (hq : 7 ≤ q) (size : 10*q+6 ≤ 3*W.card) :
    ∃ x ∈ W, ∃ z ∈ W, ∃ y ∈ W, ∃ A B : Finset V,
      R x z ∧ R x y ∧ R z y ∧ A.card=q ∧ B.card=q ∧ Disjoint A B ∧
      A ⊆ out R W y ∧ B ⊆ out R W z ∧ Disjoint (A ∪ B) {x,z,y} := by
  obtain ⟨x,hx,z,hz,y,hy,xz,xy,zy,a,b,c⟩ := Sharp.double_star R T W q hq size
  obtain ⟨A,hA,B,hB,u,v,d⟩ := two_lists _ _ q a b c
  refine ⟨x,hx,z,hz,y,hy,A,B,xz,xy,zy,u,v,d,hA,hB.trans (erase_subset _ _),?_⟩
  have no : ∀ {i j}, R i j → ¬ R j i :=
    fun {i j} h => (T.2 i j (by rintro rfl; exact T.1 _ h)).mp h
  apply disjoint_left.mpr
  intro w hw he
  simp only [mem_insert,mem_singleton] at he
  rcases mem_union.mp hw with m|m
  · have r := (mem_filter.mp (hA m)).2
    rcases he with rfl|rfl|rfl
    · exact no xy r
    · exact no zy r
    · exact T.1 _ r
  · obtain ⟨ne,k⟩ := mem_erase.mp (hB m)
    have r := (mem_filter.mp k).2
    rcases he with rfl|rfl|rfl
    · exact no xz r
    · exact T.1 _ r
    · exact ne rfl

#print axioms two_lists
#print axioms realize
end SumnerLowDegree.TwoStars
