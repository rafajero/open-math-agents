import Band
namespace SumnerLowDegree.Leaves
open Run Finset Triple Degrees Pivot
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

def Flex (S P U : Finset V) (B C : Finset V → V → Prop) (b c : ℕ) (p : V) : Prop :=
  ∀ J ⊆ P, J=P ∨ (c=1 ∧ 2 ≤ J.card) → Can R S J U B C b c p

theorem increase {S P U L : Finset V} {B C : Finset V → V → Prop} {b c : ℕ} {p : V}
    (sub : U ⊆ L) (ok : Flex R S P U B C b c p) : Flex R S P L B C b c p :=
  fun J jp good => Pivot.mono R sub (ok J jp good)

theorem always {S P U : Finset V} {B C : Finset V → V → Prop} {b c : ℕ} {p : V}
    (T : Tour R) (us : U ⊆ Common R S P) (ok : ForkIn R B C b c U p) :
    Flex R S P U B C b c p := by
  intro J jp _
  apply Pivot.fixed R T _ ok
  intro z hz
  exact mem_filter.mpr ⟨(mem_filter.mp (us hz)).1,fun v hv => (mem_filter.mp (us hz)).2 v (jp hv)⟩

theorem selectPivot (T : Tour R) {S P L : Finset V} {m b c : ℕ} (_ls : L ⊆ S)
    {B C : Finset V → V → Prop}
    (all : ∀ U ⊆ L, U.card=m → ∃ p ∈ U, Flex R S P U B C b c p) (big : m ≤ L.card) :
    ∃ p ∈ L, Flex R S P L B C b c p ∧ 2*(out R L p).card+2 ≤ L.card+m := by
  classical
  let Q := L.filter (Flex R S P L B C b c)
  have ql : Q ⊆ L := filter_subset _ _
  have few : (L \ Q).card < m := by
    by_contra! many
    obtain ⟨U,_,u,h⟩ := exists_subsuperset_card_eq (empty_subset (L \ Q)) (by simp) many
    have ul := u.trans (show L \ Q ⊆ L from sdiff_subset)
    obtain ⟨p,hp,ok⟩ := all U ul h
    exact (mem_sdiff.mp (u hp)).2 (mem_filter.mpr ⟨ul hp,increase R ul ok⟩)
  have sub := card_sdiff_add_card_eq_card ql
  have pos : 0<Q.card := by omega
  obtain ⟨p,hp,min⟩ := exists_min_image Q (fun p => (out R Q p).card) (card_pos.mp pos)
  have t := sum_le_sum min
  rw [sum_const,smul_eq_mul] at t
  have small : 2*(out R Q p).card + 1 ≤ Q.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have z := Weighted.total R T Q
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm Q.card 2]
    omega
  have split : out R L p ⊆ out R Q p ∪ (L \ Q) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    by_cases a : x ∈ Q
    · exact mem_union_left _ (mem_filter.mpr ⟨a,v⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨u,a⟩)
  have := (card_le_card split).trans (card_union_le _ _)
  exact ⟨p,ql hp,(mem_filter.mp hp).2,by omega⟩


#print axioms increase
#print axioms always
#print axioms selectPivot
end SumnerLowDegree.Leaves
