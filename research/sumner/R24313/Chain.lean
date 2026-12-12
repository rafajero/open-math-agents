import PairPool
namespace SumnerLowDegree.Run
open Finset Triple Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

def Common (S P : Finset V) := S.filter fun z => ∀ p ∈ P, R p z

theorem nextRoot (T : Tour R) {S L : Finset V} {m b c : ℕ} (ls : L ⊆ S)
    {B C : Finset V → V → Prop}
    (all : ∀ U ⊆ S, U.card=m → ∃ p ∈ U, ForkIn R B C b c U p) (big : m ≤ L.card) :
    ∃ p ∈ L, ForkIn R B C b c L p ∧ 2*(out R L p).card+2 ≤ L.card+m := by
  classical
  let Q := L.filter (ForkIn R B C b c L)
  have ql : Q ⊆ L := filter_subset _ _
  have few : (L \ Q).card < m := by
    by_contra! many
    obtain ⟨U,_,u,h⟩ := exists_subsuperset_card_eq (empty_subset (L \ Q)) (by simp) many
    have ul := u.trans (show L \ Q ⊆ L from sdiff_subset)
    obtain ⟨p,hp,Y,y,Z,z,g⟩ := all U (ul.trans ls) h
    exact (mem_sdiff.mp (u hp)).2 (mem_filter.mpr ⟨ul hp,Y,y.trans ul,Z,z.trans ul,g⟩)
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

omit [DecidableRel R] in
theorem twoPools {U W : Finset V} {t : ℕ} (u : t ≤ U.card) (w : t ≤ W.card) :
    ∃ J : Finset V, U ∩ W ⊆ J ∧ t ≤ (U ∩ J).card ∧ t ≤ (W ∩ J).card ∧
      J.card ≤ max (U ∩ W).card (2*t-(U ∩ W).card) := by
  by_cases h : t ≤ (U ∩ W).card
  · exact ⟨U ∩ W,Subset.rfl,h.trans (card_le_card (subset_inter inter_subset_left Subset.rfl)),
      h.trans (card_le_card (subset_inter inter_subset_right Subset.rfl)),le_max_left _ _⟩
  obtain ⟨X,a,b,c⟩ := exists_subsuperset_card_eq (show U ∩ W ⊆ U from inter_subset_left) (le_of_not_ge h) u
  obtain ⟨Y,d,e,f⟩ := exists_subsuperset_card_eq (show U ∩ W ⊆ W from inter_subset_right) (le_of_not_ge h) w
  have i := card_le_card (subset_inter a d)
  have j := card_union_add_card_inter X Y
  refine ⟨X ∪ Y,a.trans subset_union_left,?_,?_,by omega⟩
  · exact c ▸ card_le_card (subset_inter b (show X ⊆ X ∪ Y from subset_union_left))
  · exact f ▸ card_le_card (subset_inter e (show Y ⊆ X ∪ Y from subset_union_right))

theorem hit (T : Tour R) {S P : Finset V} {p : V} (_hp : p ∈ Common R S P)
    {z : V} (zs : z ∈ S) (zp : z ∉ insert p P) (no : z ∉ out R (Common R S P) p) :
    ∃ q ∈ insert p P, R z q := by
  by_contra e
  have beats (q : V) (hq : q ∈ insert p P) : R q z :=
    (T.2 q z (fun eq => zp (eq ▸ hq))).mpr (fun t => e ⟨q,hq,t⟩)
  exact no (mem_filter.mpr ⟨mem_filter.mpr ⟨zs,fun q hq => beats q (mem_insert_of_mem hq)⟩,
    beats p (mem_insert_self _ _)⟩)

#print axioms nextRoot
#print axioms twoPools
#print axioms hit
end SumnerLowDegree.Run
