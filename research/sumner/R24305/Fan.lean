import Terminal
open Finset
namespace SumnerLowDegree.Terminal
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem reserved_fan (T : Tour R) {F W : Finset V} {a b t : ℕ}
    (sub : W ⊆ F) (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (wide : 2*b+2*t < W.card+2)
    (room : 3*a+2*b+t ≤ F.card+3) :
    ∃ x ∈ W, t ≤ (out R (F.filter fun y =>
      a ≤ (inc R F y).card ∧ b ≤ (out R F y).card) x).card := by
  let A := F.filter fun v => (inc R F v).card ≤ a-1
  let L := F.filter fun v => (out R F v).card ≤ b-1
  let B := F.filter fun y => a ≤ (inc R F y).card ∧ b ≤ (out R F y).card
  have smallA : A.card ≤ 2*(a-1)+1 := low (fun x y => R y x) (Reversal.reverseTour R T) F _
  have smallL : L.card ≤ 2*(b-1)+1 := low R T F _
  have big : a+t ≤ B.card+1 := by
    have subF : F ⊆ B ∪ (A ∪ L) := by
      intro y hy
      simp only [A,B,L,mem_union,mem_filter,hy,true_and]
      omega
    have := (card_le_card subF).trans (card_union_le _ _)
    have u := card_union_le A L
    omega
  by_contra! fail
  have few : (W ∩ B).card ≤ 2*(t-1)+1 := by
    apply le_trans _ (low R T (W ∩ B) (t-1))
    apply card_le_card
    intro x hx
    have h : (out R B x).card < t := fail x (mem_inter.mp hx).1
    exact mem_filter.mpr ⟨hx,(card_le_card (filter_subset_filter _ inter_subset_right)).trans
      (Nat.le_sub_one_of_lt h)⟩
  have cov : W ⊆ W ∩ B ∪ L := by
    intro x hx
    by_cases xb : x ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,xb⟩)
    have cover : B ⊆ inc R F x ∪ out R B x := by
      intro y hy
      by_cases arc : R x y
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,arc⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hy).1,
        (T.2 y x (by rintro rfl; contradiction)).mpr arc⟩)
    have h := (card_le_card cover).trans (card_union_le _ _)
    have f : (out R B x).card < t := fail x hx
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨sub hx,?_⟩
    by_contra! bad
    exact xb (mem_filter.mpr ⟨sub hx,by omega,by omega⟩)
  have := (card_le_card cov).trans (card_union_le _ _)
  omega

theorem fan_budget (P Q t m s : ℕ) (ht : 1 ≤ t) (sz : s=P+Q+t)
    (large : 2*Q+4*t < s+4) (room : s+2*Q+3*t ≤ m+5) :
    2*(Q+t-1)+2*t < s+2 ∧ 3*s+2*(Q+t-1)+t ≤ m+2*s+3 := by omega

#print axioms reserved_fan
#print axioms fan_budget
end SumnerLowDegree.Terminal

namespace SumnerLowDegree.Terminal
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem fan_centers (T : Tour R) {F W : Finset V} {P Q t m s : ℕ}
    (sub : W ⊆ F) (ht : 1 ≤ t) (hq : 1 ≤ Q)
    (sz : s=P+Q+t) (hw : W.card=s) (hf : F.card=m+2*s)
    (large : 2*Q+4*t < s+4) (room : s+2*Q+3*t ≤ m+5) :
    ∃ x ∈ W, ∃ C : Finset V, C.card=t ∧
      ∀ y ∈ C, y ∈ F ∧ R x y ∧ s ≤ (inc R F y).card ∧
        Q+t-1 ≤ (out R F y).card := by
  obtain ⟨l,r⟩ := fan_budget P Q t m s ht sz large room
  obtain ⟨x,hx,n⟩ := reserved_fan R T (a:=s) (b:=Q+t-1) (t:=t)
    sub (by omega) (by omega) ht (by omega) (by omega)
  obtain ⟨C,hC,cs⟩ := exists_subset_card_eq n
  refine ⟨x,hx,C,cs,?_⟩
  intro y hy
  obtain ⟨g,arc⟩ := mem_filter.mp (hC hy)
  exact ⟨(mem_filter.mp g).1,arc,(mem_filter.mp g).2⟩

#print axioms fan_centers
end SumnerLowDegree.Terminal

namespace SumnerLowDegree.Terminal
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
theorem fan_or_inputs (T : Tour R) {F W : Finset V} {a b t : ℕ}
    (_sub : W ⊆ F) (ha : 1 ≤ a) (hb : 1 ≤ b) (_ht : 1 ≤ t)
    (room : 3*a+2*b+t ≤ F.card+2) :
    (∀ x ∈ W, a ≤ (inc R F x).card) ∨ ∃ x ∈ W, t ≤ (out R (F.filter fun y =>
      a ≤ (inc R F y).card ∧ b ≤ (out R F y).card) x).card := by
  let A := F.filter fun v => (inc R F v).card ≤ a-1
  let L := F.filter fun v => (out R F v).card ≤ b-1
  let B := F.filter fun y => a ≤ (inc R F y).card ∧ b ≤ (out R F y).card
  have smallA : A.card ≤ 2*(a-1)+1 := low (fun x y => R y x) (Reversal.reverseTour R T) F _
  have smallL : L.card ≤ 2*(b-1)+1 := low R T F _
  have big : a+t ≤ B.card := by
    have subF : F ⊆ B ∪ (A ∪ L) := by
      intro y hy
      simp only [A,B,L,mem_union,mem_filter,hy,true_and]
      omega
    have := (card_le_card subF).trans (card_union_le _ _)
    have u := card_union_le A L
    omega
  rw [or_comm]
  apply or_iff_not_imp_left.mpr
  intro fail
  push Not at fail

  intro x hx
  have cover : B ⊆ insert x (inc R F x ∪ out R B x) := by
    intro y hy
    by_cases eq : y=x
    · exact mem_insert.mpr (Or.inl eq)
    apply mem_insert_of_mem
    by_cases arc : R x y
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,arc⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hy).1,(T.2 y x eq).mpr arc⟩)
  have h := (card_le_card cover).trans (card_insert_le _ _)
  have k := card_union_le (inc R F x) (out R B x)
  have f : (out R B x).card < t := fail x hx
  omega

theorem balanced_fan (P Q t m s : ℕ) (ht : 1 ≤ t) (sz : s=P+Q+t)
    (budget : Q ≤ P) (room : s+2*Q+3*t ≤ m+4) :
    (1+t+Q)+Q-1 ≤ s ∧ 3*s+2*(Q+t-1)+t ≤ m+2*s+2 := by omega

#print axioms fan_or_inputs
#print axioms balanced_fan
end SumnerLowDegree.Terminal
