import Band
namespace SumnerLowDegree.Leaves
open Run Finset Triple Degrees Pivot
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
set_option maxHeartbeats 2600000 in
theorem trim {S P : Finset V} {p : V} {a b c t : ℕ}
    (bal : (b=2*c+7 ∨ b=2*c+8)) (tc : t+2=2*b) (a0 : a ≤ b+c) (c0 : 1 ≤ c)
    (count : P.card ≤ 3 ∨ (P.card ≤ 4 ∧ 3 ≤ c) ∨ (P.card ≤ 6 ∧ 9 ≤ c))
    (small : (out R (Common R S P) p).card+P.card ≤ 2*(b+c)+1)
    (tiny : b+c+4 ≤ (out R (Common R S P) p).card+P.card)
    (pair : c=1 → ∀ J ⊆ P, J.card=2 → b+c+2 ≤ (out R (Common R S J) p).card) :
    ∃ I ⊆ P, (out R (Common R S I) p).card + I.card ≤ 2*(b+c)+1 ∧
      (2*t + I.card ≤ (out R (Common R S I) p).card + 2*(b+c)+2 ∨
      a+t ≤ (out R S p).card) := by
  classical
  let H (I : Finset V) := out R (Common R S I) p
  let F := P.powerset.filter fun I => (H I).card+I.card ≤ 2*(b+c)+1
  have pos : P ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,small⟩
  obtain ⟨I,m,least⟩ := exists_min_image F Finset.card ⟨P,pos⟩
  obtain ⟨ip,ok⟩ := mem_filter.mp m
  have sub := mem_powerset.mp ip
  have ct := card_le_card sub
  refine ⟨I,sub,ok,?_⟩
  have le : H P ⊆ H I := by
    intro y hy
    obtain ⟨z,g⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp z).1,
      fun j hj => (mem_filter.mp z).2 j (sub hj)⟩,g⟩
  have hh := card_le_card le
  change b+c+4 ≤ (H P).card+P.card at tiny
  change 2*t + I.card ≤ (H I).card + 2*(b+c)+2 ∨ a+t ≤ (out R S p).card
  by_contra! bad
  have two : 2 ≤ I.card := by
    by_contra! few
    obtain ⟨J,ij,jp,jc⟩ := exists_subsuperset_card_eq sub (show I.card ≤ 2 by omega) (by omega)
    have lo : b+c+2 ≤ (H J).card := pair (by omega) J jp jc
    have z : H J ⊆ H I := by
      intro y hy
      obtain ⟨r,g⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp r).1,
        fun j hj => (mem_filter.mp r).2 j (ij hj)⟩,g⟩
    have := card_le_card z
    omega
  let E (x : V) := H (I.erase x) \ H I
  let g := 2*(b+c)+3-I.card-(H I).card
  have large (x : V) (hx : x ∈ I) : g ≤ (E x).card := by
    have r := card_erase_add_one hx
    have no : ¬ (H (I.erase x)).card+(I.erase x).card ≤ 2*(b+c)+1 := by
      intro k
      have := least (I.erase x) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),k⟩)
      omega
    have := diff_room (H (I.erase x)) (H I)
    unfold E g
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
  have bound : I.biUnion E ⊆ out R S p \ H I := by
    intro z hz
    obtain ⟨x,_,a⟩ := mem_biUnion.mp hz
    obtain ⟨a,b⟩ := mem_sdiff.mp a
    obtain ⟨c,e⟩ := mem_filter.mp a
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp c).1,e⟩,b⟩
  have u := card_le_card bound
  rw [card_biUnion apart] at u
  have sum := card_sdiff_add_card_eq_card (show H I ⊆ out R S p from
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
  have gg := Nat.mul_le_mul_right g two
  unfold g at gg many
  omega
#print axioms trim
end SumnerLowDegree.Leaves
