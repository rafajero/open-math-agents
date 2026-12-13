import Complete
namespace SumnerLowDegree.Sequence
open Run Finset Triple Degrees Pivot
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
theorem prune8 (T : Tour R) {S P : Finset V} {p : V}
    (size : S.card ≤ 32) (ps : P ⊆ S) (pc : P.card=3) (hp : p ∈ Common R S P)
    (h : (out R (Common R S P) p).card=9) :
    ∃ I ⊆ P, (out R (Common R S I) p).card + I.card ≤ 17 ∧
      24 + I.card ≤ (out R (Common R S I) p).card + 17 := by
  classical
  let H (I : Finset V) := out R (Common R S I) p
  change (H P).card=9 at h
  have boundP : P ⊆ inc R S p := fun x hx => mem_filter.mpr ⟨ps hx,(mem_filter.mp hp).2 x hx⟩
  have uP := card_le_card boundP
  have tot := Degrees.split R T (mem_filter.mp hp).1
  by_contra no
  let E (x : V) := H (P.erase x) \ H P
  have large (x : V) (hx : x ∈ P) : 7 ≤ (E x).card := by
    have r := card_erase_add_one hx
    have sub : H P ⊆ H (P.erase x) := by
      intro y hy
      obtain ⟨c,a⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp c).1,
        fun j hj => (mem_filter.mp c).2 j (mem_erase.mp hj).2⟩,a⟩
    have lo := card_le_card sub
    have hi : 16 ≤ (H (P.erase x)).card := by
      by_contra! small
      apply no
      refine ⟨P.erase x,erase_subset _ _,?_,?_⟩ <;> unfold H at * <;> omega
    have := diff_room (H (P.erase x)) (H P)
    unfold E
    omega
  have many := sum_le_sum large
  rw [sum_const,smul_eq_mul] at many
  have apart : (P : Set V).PairwiseDisjoint E := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    obtain ⟨c,e⟩ := mem_filter.mp a
    obtain ⟨f,g⟩ := mem_filter.mp c
    have j := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hy).1).1).2
    apply b
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨f,?_⟩,e⟩
    intro v hv
    by_cases k : v=x
    · exact j v (mem_erase.mpr ⟨k.symm ▸ ne,hv⟩)
    exact g v (mem_erase.mpr ⟨k,hv⟩)
  have bound : P.biUnion E ⊆ out R S p \ H P := by
    intro z hz
    obtain ⟨x,_,a⟩ := mem_biUnion.mp hz
    obtain ⟨a,b⟩ := mem_sdiff.mp a
    obtain ⟨c,e⟩ := mem_filter.mp a
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp c).1,e⟩,b⟩
  have u := card_le_card bound
  rw [card_biUnion apart] at u
  have sum := card_sdiff_add_card_eq_card (show H P ⊆ out R S p from
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
  omega
#print axioms prune8
end SumnerLowDegree.Sequence
