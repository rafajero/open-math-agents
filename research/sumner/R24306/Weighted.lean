import TwoStars
open Finset
namespace SumnerLowDegree.Weighted
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem total (T : Tour R) (S : Finset V) :
    2*(∑ v ∈ S, (out R S v).card) + S.card = S.card*S.card := by
  have bal : (∑ v ∈ S, (out R S v).card) = ∑ v ∈ S, (inc R S v).card := by
    simp only [out,inc,card_filter]
    exact sum_comm
  rw [two_mul]
  conv_lhs => rhs; rw [← Nat.mul_one S.card, ← smul_eq_mul, ← sum_const]
  conv_lhs => lhs; rhs; rw [bal]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_const_nat fun x hx => Degrees.split R T hx

theorem arithmetic (s h q D L I : ℕ) (sz : 2*q+5 ≤ s)
    (large : (2*q+1)*(q+1) < (s-2)*(s-1-2*q))
    (allD : 2*(D+L)+s=s*s) (low : L ≤ (s-h)*q) (sub : h ≤ s)
    (tot : 2*I+h=h*h) (cap : 2*D+I ≤ h*(4*q+1)+2*(s-1-2*q)) : False := by
  have sq : (2*q+1)*(2*q+2)+h*h ≥ h*(4*q+3) := by
    by_cases z : h ≤ 2*q+1
    · have := Nat.mul_le_mul_right (2*q+2-h) z
      have hh := Nat.sub_add_cancel (show h ≤ 2*q+2 by omega)
      have e := congrArg (fun x => x*h) hh
      have f := congrArg (fun x => x*(2*q+1)) hh
      grind
    · have := Nat.mul_le_mul_right (h-(2*q+1)) (show 2*q+2 ≤ h by omega)
      have hh := Nat.sub_add_cancel (show 2*q+1 ≤ h by omega)
      have e := congrArg (fun x => x*h) hh
      have f := congrArg (fun x => x*(2*q+2)) hh
      grind
  have a : (s-h)*q+h*q=s*q := by rw [← add_mul,Nat.sub_add_cancel sub]
  have b : s-1-2*q+1+2*q=s := by omega
  have c : s-2+2=s := by omega
  have m := congrArg (fun x => x*(s-1-2*q)) c
  have n := congrArg (fun x => s*x) b
  grind

def Good (S : Finset V) (q : ℕ) : Prop :=
    ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, R x z ∧ R x y ∧ R z y ∧
      q ≤ (out R S y).card ∧ q ≤ ((out R S z).erase y).card ∧
      2*q ≤ (out R S y ∪ (out R S z).erase y).card

theorem via_inc (T : Tour R) (S H : Finset V) (q : ℕ)
    (sub : H ⊆ S) (high : ∀ v ∈ H, q < (out R S v).card)
    (y : V) (hyH : y ∈ H) (many : 2 ≤ (inc R H y).card)
    (score : 4*q < 2*(out R S y).card + (inc R H y).card) : Good R S q := by
  have hy := sub hyH
  have yy := high y hyH
  let I := inc R H y
  let B := I.filter fun x => (out R I x).card + (out R S y).card < 2*q
  let C := I.filter fun x => (inc R I x).card ≤ 0
  have smallC : C.card ≤ 1 :=
    Terminal.low (fun a b => R b a) (Reversal.reverseTour R T) I 0
  change 2 ≤ I.card at many
  change 4*q < 2*(out R S y).card + I.card at score
  have ex : ¬ I ⊆ B ∪ C := by
    intro h
    have m := (card_le_card h).trans (card_union_le _ _)
    by_cases l : 2*q ≤ (out R S y).card
    · have eb : B = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by
        have := (mem_filter.mp hz).2
        omega
      rw [eb,card_empty] at m
      omega
    have c : B.card ≤ 2*(2*q-(out R S y).card-1)+1 := by
      apply le_trans _ (Terminal.low R T I _)
      apply card_le_card
      intro z hz
      obtain ⟨a,r⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨a,by omega⟩
    omega
  obtain ⟨z,hz,good⟩ := not_subset.mp ex
  obtain ⟨hzH,zy⟩ := mem_filter.mp hz
  have hzS := sub hzH
  have zz := high z hzH
  have two : 2*q ≤ (out R I z).card + (out R S y).card := by
    by_contra! h
    exact good (mem_union_left _ (mem_filter.mpr ⟨hz,by omega⟩))
  have has : 0 < (inc R I z).card := by
    by_contra! h
    exact good (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
  obtain ⟨x,hx⟩ := card_pos.mp has
  obtain ⟨hxI,xz⟩ := mem_filter.mp hx
  obtain ⟨hxH,xy⟩ := mem_filter.mp hxI
  have hxS := sub hxH
  have dj : Disjoint (out R S y) (out R I z) := by
    apply disjoint_left.mpr
    intro u hu hv
    have uy := (mem_filter.mp (mem_filter.mp hv).1).2
    exact (T.2 u y (by rintro rfl; exact T.1 _ uy)).mp uy (mem_filter.mp hu).2
  have incl : out R I z ⊆ (out R S z).erase y := by
    intro u hu
    obtain ⟨ui,zu⟩ := mem_filter.mp hu
    obtain ⟨us,uy⟩ := mem_filter.mp ui
    exact mem_erase.mpr ⟨by rintro rfl; exact T.1 _ uy,mem_filter.mpr ⟨sub us,zu⟩⟩
  have bound := card_le_card (union_subset_union (Subset.refl (out R S y)) incl)
  rw [card_union_of_disjoint dj] at bound
  have m : y ∈ out R S z := mem_filter.mpr ⟨hy,zy⟩
  have erase := card_erase_of_mem m
  exact ⟨x,hxS,z,hzS,y,hy,xz,xy,zy,by omega,by omega,by omega⟩

theorem weighted (T : Tour R) (S : Finset V) (q : ℕ) (sz : 2*q+5 ≤ S.card)
    (large : (2*q+1)*(q+1) < (S.card-2)*(S.card-1-2*q)) : Good R S q := by
  let H := S.filter fun x => q < (out R S x).card
  have sub : H ⊆ S := filter_subset _ _
  have high : ∀ v ∈ H, q < (out R S v).card := fun v hv => (mem_filter.mp hv).2
  have low : ∀ v ∈ S \ H, (out R S v).card ≤ q := by
    intro v hv
    obtain ⟨m,k⟩ := mem_sdiff.mp hv
    exact le_of_not_gt fun h => k (mem_filter.mpr ⟨m,h⟩)
  have many : 4 ≤ H.card := by
    have a : S \ H ⊆ S.filter fun x => (out R S x).card ≤ q :=
      fun v hv => mem_filter.mpr ⟨(mem_sdiff.mp hv).1,low v hv⟩
    have := (card_le_card a).trans (Terminal.low R T S q)
    rw [card_sdiff_of_subset sub] at this
    omega
  by_contra bad
  let E := H.filter fun x => 4*q+1 < 2*(out R S x).card + (inc R H x).card
  have few (x : V) (hx : x ∈ E) : (inc R H x).card ≤ 1 := by
    obtain ⟨m,k⟩ := mem_filter.mp hx
    by_contra! big
    exact bad (via_inc R T S H q sub high x m big (by omega))
  have pair (x y : V) (hx : x ∈ E) (hy : y ∈ E) (xy : R x y) : False := by
    have u := few x hx
    have v := few y hy
    obtain ⟨xh,_⟩ := mem_filter.mp hx
    obtain ⟨yh,yt⟩ := mem_filter.mp hy
    have xw := sub xh
    have yw := sub yh
    have a := Degrees.split R T xh
    have mid : ∃ z ∈ out R H x, z ≠ y := by
      by_contra! fail
      have inc1 : out R H x ⊆ {y} := fun z hz => mem_singleton.mpr (fail z hz)
      have := card_le_card inc1
      rw [card_singleton] at this
      omega
    obtain ⟨z,hz,ne⟩ := mid
    obtain ⟨zh,xz⟩ := mem_filter.mp hz
    have zw := sub zh
    have zt := high z zh
    apply bad
    by_cases zy : R z y
    · have e := card_erase_of_mem (show y ∈ out R S z from mem_filter.mpr ⟨yw,zy⟩)
      exact ⟨x,xw,z,zw,y,yw,xz,xy,zy,by omega,by omega,
        (by omega : 2*q ≤ (out R S y).card).trans (card_le_card subset_union_left)⟩
    have yz := (T.2 y z ne.symm).mpr zy
    have e := card_erase_of_mem (show z ∈ out R S y from mem_filter.mpr ⟨zw,yz⟩)
    exact ⟨x,xw,y,yw,z,zw,xy,xz,yz,by omega,by omega,
      le_trans (by omega : 2*q ≤ ((out R S y).erase z).card) (card_le_card subset_union_right)⟩
  
  have one : E.card ≤ 1 := by
    by_contra! b
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp b
    by_cases xy : R x y
    · exact pair x y hx hy xy
    exact pair y x hy hx ((T.2 y x ne.symm).mpr xy)
  have cap : (∑ x ∈ H, (2*(out R S x).card + (inc R H x).card)) ≤
      ∑ x ∈ H, ((4*q+1) + if 4*q+1 < 2*(out R S x).card + (inc R H x).card
          then 2*(S.card-1-2*q) else 0) := by
    apply sum_le_sum
    intro x hx
    split
    · rename_i k
      have := few x (mem_filter.mpr ⟨hx,k⟩)
      have d := Degrees.split R T (sub hx)
      omega
    · omega
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at cap
  have extra := Nat.mul_le_mul_right (2*(S.card-1-2*q)) one
  rw [one_mul] at extra
  have l : (∑ x ∈ S \ H, (out R S x).card) ≤ (S.card-H.card)*q := by
    rw [← card_sdiff_of_subset sub]
    exact sum_le_card_nsmul _ _ q low
  have d := total R T S
  rw [← sum_sdiff sub,add_comm (∑ x ∈ S \ H, (out R S x).card)] at d
  have i := total (fun a b => R b a) (Reversal.reverseTour R T) H
  apply arithmetic _ _ _ _ _ _ sz large d l (card_le_card sub) i
  exact cap.trans (Nat.add_le_add_left extra _)
theorem realize (T : Tour R) (W : Finset V) (q : ℕ) (sz : 2*q+5 ≤ W.card) (large : (2*q+1)*(q+1) < (W.card-2)*(W.card-1-2*q)) :
    ∃ x ∈ W, ∃ z ∈ W, ∃ y ∈ W, ∃ A B : Finset V,
      R x z ∧ R x y ∧ R z y ∧ A.card=q ∧ B.card=q ∧ Disjoint A B ∧
      A ⊆ out R W y ∧ B ⊆ out R W z ∧ Disjoint (A ∪ B) {x,z,y} := by
  obtain ⟨x,hx,z,hz,y,hy,xz,xy,zy,a,b,c⟩ := weighted R T W q sz large
  obtain ⟨A,hA,B,hB,u,v,d⟩ := TwoStars.two_lists _ _ q a b c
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

#print axioms total
#print axioms arithmetic
#print axioms via_inc
#print axioms weighted
#print axioms realize
end SumnerLowDegree.Weighted
