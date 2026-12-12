import Chain
namespace SumnerLowDegree.Run
open Finset Triple Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem prune {S P : Finset V} {p : V} {d : ℕ}
    (size : S.card ≤ 4*d) (big : 32 ≤ d)
    (count : P.card ≤ 6)
    (cross : (out R (Common R S P) p).card + P.card ≤ 2*d+1) :
    ∃ I ⊆ P, (out R (Common R S I) p).card + I.card ≤ 2*d+1 ∧
      ((out R (Common R S I) p).card + I.card ≤ d+1 ∨
       d + I.card ≤ (out R (Common R S I) p).card + 5) := by
  classical
  let H (I : Finset V) := out R (Common R S I) p
  let F := P.powerset.filter fun I => (H I).card+I.card ≤ 2*d+1
  have pos : P ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,cross⟩
  obtain ⟨I,m,least⟩ := exists_min_image F Finset.card ⟨P,pos⟩
  obtain ⟨ip,ok⟩ := mem_filter.mp m
  have sub := mem_powerset.mp ip
  have ct := (card_le_card sub).trans count
  refine ⟨I,sub,ok,?_⟩
  change (H I).card + I.card ≤ d+1 ∨ d + I.card ≤ (H I).card+5
  by_contra! bad
  have four : 4 ≤ I.card := by omega
  let E (x : V) := H (I.erase x) \ H I
  have large (x : V) (hx : x ∈ I) : d-3 ≤ (E x).card := by
    have r := card_erase_add_one hx
    have no : ¬ (H (I.erase x)).card+(I.erase x).card ≤ 2*d+1 := by
      intro k
      have := least (I.erase x) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),k⟩)
      omega
    have := diff_room (H (I.erase x)) (H I)
    unfold E
    omega
  have many := sum_le_sum large
  rw [sum_const,smul_eq_mul] at many
  have apart : (I : Set V).PairwiseDisjoint E := by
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
  have bound : I.biUnion E ⊆ S \ H I := by
    intro z hz
    obtain ⟨x,_,a⟩ := mem_biUnion.mp hz
    obtain ⟨a,b⟩ := mem_sdiff.mp a
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp a).1).1,b⟩
  have u := card_le_card bound
  rw [card_biUnion apart] at u
  have sum := card_sdiff_add_card_eq_card (show H I ⊆ S from
    fun z hz => (mem_filter.mp (mem_filter.mp hz).1).1)
  have := Nat.mul_le_mul_right (d-3) four
  omega
#print axioms prune
end SumnerLowDegree.Run
