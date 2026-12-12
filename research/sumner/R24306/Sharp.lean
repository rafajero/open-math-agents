import Terminal
open Finset
namespace SumnerLowDegree.Sharp
open Degrees

theorem count_bound (s q d l : ℕ) (hq : 7 ≤ q) (size : 10*q+3 ≤ 3*s)
    (mx : s ≤ 2*d+1) (cap : d ≤ 2*q)
    (cnt : s*s + 2*l*d ≤ s + 2*s*d + 2*l*q) :
    l+4*q+2 < s+d := by
  by_contra! h
  have p := Nat.mul_le_mul_right (d-q) h
  have pos : q ≤ d := by omega
  have r := Nat.mul_le_mul_left (6*q+4-2*d) cap
  have z := Nat.mul_le_mul_left (3*s+4*q) size
  have u := Nat.mul_le_mul_left q hq
  rw [Nat.mul_sub, Nat.mul_sub] at p
  rw [Nat.sub_mul, Nat.sub_mul] at r
  have pp := Nat.mul_le_mul_left (s+d) pos
  have pq := Nat.mul_le_mul_left (l+4*q+2) pos
  have rr := Nat.mul_le_mul_right d (show 2*d ≤ 6*q+4 by omega)
  have rt := Nat.mul_le_mul_right (2*q) (show 2*d ≤ 6*q+4 by omega)
  have p1 : (s+d)*d+(l+4*q+2)*q ≤ (l+4*q+2)*d+(s+d)*q := by omega
  have r1 : (6*q+4)*d+2*d*(2*q) ≤ (6*q+4)*(2*q)+2*d*d := by omega
  clear p r pp pq rr rt
  grind

theorem high_bound (r q l : ℕ) (hq : 7 ≤ q) (size : 10*q ≤ 3*r+3)
    (cnt : r*r + 2*l*(2*q) ≤ r + 2*r*(2*q) + 2*l*q) : l+1 < 2*q := by
  by_contra! h
  have p := Nat.mul_le_mul_right q h
  have z := Nat.mul_le_mul_left (3*r-(2*q+6)) size
  have a : 2*q+6 ≤ 3*r := by omega
  have u := Nat.mul_le_mul_left q hq
  rw [Nat.sub_mul, Nat.sub_mul] at z
  have za := Nat.mul_le_mul_right (10*q) a
  have zb := Nat.mul_le_mul_right (3*r+3) a
  have z1 : 3*r*(10*q)+(2*q+6)*(3*r+3) ≤ 3*r*(3*r+3)+(2*q+6)*(10*q) := by omega
  clear z za zb
  grind
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem tally (T : Tour R) (S : Finset V) (q d : ℕ)
    (upper : ∀ x ∈ S, (out R S x).card ≤ d) :
    S.card*S.card + 2*(S.filter fun x => (out R S x).card ≤ q).card*d ≤
    S.card + 2*S.card*d + 2*(S.filter fun x => (out R S x).card ≤ q).card*q := by
  have bal : (∑ v ∈ S, (out R S v).card) = ∑ v ∈ S, (inc R S v).card := by
    simp only [out,inc,card_filter]
    exact sum_comm
  have cap : (∑ v ∈ S, ((out R S v).card +
      if (out R S v).card ≤ q then d else 0)) ≤ ∑ v ∈ S, (d + if (out R S v).card ≤ q then q else 0) := by
    apply sum_le_sum
    intro v hv
    have := upper v hv
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib (s:=S) (f:=fun _ => d), ← sum_filter, ← sum_filter, sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul] at cap
  have eq : (∑ v ∈ S, (out R S v).card) + (∑ v ∈ S, (out R S v).card) + S.card =
      S.card*S.card := by
    conv_lhs => rhs; rw [← Nat.mul_one S.card, ← smul_eq_mul, ← sum_const]
    conv_lhs => lhs; rhs; rw [bal]
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_const_nat fun x hx => Degrees.split R T hx
  grind

theorem fork (T : Tour R) (S : Finset V) (q : ℕ) (hq : 7 ≤ q)
    (size : 10*q+3 ≤ 3*S.card) (upper : ∀ x ∈ S, (out R S x).card ≤ 2*q) :
    ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, R x z ∧ R x y ∧ R z y ∧
      q ≤ (out R S y).card ∧ q ≤ ((out R S z).erase y).card ∧
      2*q ≤ (out R S y ∪ (out R S z).erase y).card := by
  obtain ⟨y,hy,top⟩ := exists_max_image S (fun y => (out R S y).card)
    (card_pos.mp (by omega))
  have mx : S.card ≤ 2*(out R S y).card+1 := by
    apply le_trans _ (Terminal.low R T S _)
    exact card_le_card fun v hv => mem_filter.mpr ⟨hv,top v hv⟩
  let I := inc R S y
  have sz : (out R S y).card + I.card + 1 = S.card := Degrees.split R T hy
  have up := upper y hy
  let A := S.filter fun x => (out R S x).card ≤ q
  let B := I.filter fun x => (out R I x).card + (out R S y).card < 2*q
  let C := I.filter fun x => (inc R I x).card ≤ 0
  have smallA : A.card+4*q+2 < S.card+(out R S y).card :=
    count_bound _ _ _ _ hq size mx up (tally R T S q _ top)
  have smallB : B.card + 2*(out R S y).card ≤ 4*q := by
    by_cases h : (out R S y).card = 2*q
    · have eb : B = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by
        have := (mem_filter.mp hz).2
        omega
      rw [eb,card_empty]
      omega
    have c : B.card ≤ 2*(2*q-(out R S y).card-1)+1 := by
      apply le_trans _ (Terminal.low R T I _)
      apply card_le_card
      intro z hz
      obtain ⟨m,r⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨m,by omega⟩
    omega
  have smallC : C.card ≤ 1 :=
    Terminal.low (fun a b => R b a) (Reversal.reverseTour R T) I 0
  have ex : ¬ I ⊆ A ∪ B ∪ C := by
    intro h
    have := (card_le_card h).trans (card_union_le _ _)
    have h' := card_union_le A B
    omega
  obtain ⟨z,hz,good⟩ := not_subset.mp ex
  obtain ⟨hzS,zy⟩ := mem_filter.mp hz
  have total : q < (out R S z).card := by
    by_contra! h
    exact good (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hzS,h⟩)))
  have two : 2*q ≤ (out R I z).card + (out R S y).card := by
    by_contra! h
    exact good (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,by omega⟩)))
  have has : 0 < (inc R I z).card := by
    by_contra! h
    exact good (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
  obtain ⟨x,hx⟩ := card_pos.mp has
  obtain ⟨hxI,xz⟩ := mem_filter.mp hx
  obtain ⟨hxS,xy⟩ := mem_filter.mp hxI
  have dj : Disjoint (out R S y) (out R I z) := by
    apply disjoint_left.mpr
    intro u hu hv
    have uy := (mem_filter.mp (mem_filter.mp hv).1).2
    exact (T.2 u y (by rintro rfl; exact T.1 _ uy)).mp uy (mem_filter.mp hu).2
  have sub : out R I z ⊆ (out R S z).erase y := by
    intro u hu
    obtain ⟨ui,zu⟩ := mem_filter.mp hu
    obtain ⟨us,uy⟩ := mem_filter.mp ui
    exact mem_erase.mpr ⟨by rintro rfl; exact T.1 _ uy,mem_filter.mpr ⟨us,zu⟩⟩
  have bound := card_le_card (union_subset_union (Subset.refl (out R S y)) sub)
  rw [card_union_of_disjoint dj] at bound
  have m : y ∈ out R S z := mem_filter.mpr ⟨hy,zy⟩
  have erase := card_erase_of_mem m
  exact ⟨x,hxS,z,hzS,y,hy,xz,xy,zy,by omega,by omega,by omega⟩
theorem double_star (T : Tour R) (W : Finset V) (q : ℕ) (hq : 7 ≤ q)
    (size : 10*q+6 ≤ 3*W.card) :
    ∃ x ∈ W, ∃ z ∈ W, ∃ y ∈ W, R x z ∧ R x y ∧ R z y ∧
      q ≤ (out R W y).card ∧ q ≤ ((out R W z).erase y).card ∧
      2*q ≤ (out R W y ∪ (out R W z).erase y).card := by
  let H := W.filter fun v => 2*q < (out R W v).card
  by_cases h : H.card ≤ 1
  · let S := W \ H
    have sub : S ⊆ W := sdiff_subset
    have room : 10*q+3 ≤ 3*S.card := by
      have r : W.card ≤ S.card + H.card := card_le_card_sdiff_add_card
      omega
    have cap : ∀ x ∈ S, (out R S x).card ≤ 2*q := by
      intro x hx
      have k : (out R W x).card ≤ 2*q :=
        le_of_not_gt fun g => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨sub hx,g⟩)
      exact (card_le_card (filter_subset_filter _ sub)).trans k
    obtain ⟨x,hx,z,hz,y,hy,xz,xy,zy,a,b,c⟩ := fork R T S q hq room cap
    have A : out R S y ⊆ out R W y := filter_subset_filter _ sub
    have B : (out R S z).erase y ⊆ (out R W z).erase y := erase_subset_erase _ (filter_subset_filter _ sub)
    exact ⟨x,sub hx,z,sub hz,y,sub hy,xz,xy,zy,a.trans (card_le_card A),
      b.trans (card_le_card B),c.trans (card_le_card (union_subset_union A B))⟩
  have hs : ∃ x ∈ H, ∃ y ∈ H, R x y := by
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (not_le.mp h)
    by_cases arc : R i j
    · exact ⟨i,hi,j,hj,arc⟩
    exact ⟨j,hj,i,hi,(T.2 j i ne.symm).mpr arc⟩
  have best : ∃ x ∈ H, ∃ y ∈ H, R x y ∧ (3 < H.card → 1 < (out R H x).card) := by
    by_cases small : H.card ≤ 3
    · obtain ⟨x,hx,y,hy,xy⟩ := hs
      exact ⟨x,hx,y,hy,xy,by omega⟩
    have more : ∃ x ∈ H, 1 < (out R H x).card := by
      by_contra! f
      exact small ((card_le_card (show H ⊆ H.filter (fun x => (out R H x).card ≤ 1)
        from fun x hx => mem_filter.mpr ⟨hx,f x hx⟩)).trans (Terminal.low R T H 1))
    obtain ⟨x,hx,big⟩ := more
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (out R H x).card)
    exact ⟨x,hx,y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,fun _ => big⟩
  obtain ⟨x,hx,y,hy,xy,many⟩ := best
  obtain ⟨xw,top⟩ := mem_filter.mp hx
  obtain ⟨yw,yt⟩ := mem_filter.mp hy
  let A := W.filter fun z => (out R W z).card ≤ q
  have mid : ∃ z ∈ out R W x, z ≠ y ∧ q < (out R W z).card := by
    by_contra! fail
    have ab : out R W x ⊆ insert y A := by
      intro z hz
      by_cases eq : z=y
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hz).1,fail z hz eq⟩)
    have aux := (card_le_card ab).trans (card_insert_le _ _)
    have few : H.card ≤ 3 := by
      by_contra! big
      have only : out R H x ⊆ {y} := by
        intro z hz
        obtain ⟨zh,arc⟩ := mem_filter.mp hz
        obtain ⟨zw,b⟩ := mem_filter.mp zh
        apply mem_singleton.mpr
        by_contra ne
        have := fail z (mem_filter.mpr ⟨zw,arc⟩) ne
        omega
      have := card_le_card only
      rw [card_singleton] at this
      exact (not_le.mpr (many big)) this
    let S := W \ H
    have sub : S ⊆ W := sdiff_subset
    have room : 10*q ≤ 3*S.card+3 := by
      have a : W.card ≤ S.card + H.card := card_le_card_sdiff_add_card
      omega
    have cap : ∀ z ∈ S, (out R S z).card ≤ 2*q := by
      intro z hz
      have k : (out R W z).card ≤ 2*q :=
        le_of_not_gt fun g => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨sub hz,g⟩)
      exact (card_le_card (filter_subset_filter _ sub)).trans k
    have a := high_bound _ _ _ hq room (tally R T S q _ cap)
    have incl : A ⊆ S.filter fun z => (out R S z).card ≤ q := by
      intro z hz
      obtain ⟨zw,b⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨zw,fun k => by have := (mem_filter.mp k).2; omega⟩,
        (card_le_card (filter_subset_filter _ sub)).trans b⟩
    have := card_le_card incl
    omega
  obtain ⟨z,hz,ne,zt⟩ := mid
  obtain ⟨zw,xz⟩ := mem_filter.mp hz
  by_cases zy : R z y
  · have e := card_erase_of_mem (show y ∈ out R W z from mem_filter.mpr ⟨yw,zy⟩)
    exact ⟨x,xw,z,zw,y,yw,xz,xy,zy,by omega,by omega,
      (Nat.le_of_lt yt).trans (card_le_card subset_union_left)⟩
  have yz := (T.2 y z ne.symm).mpr zy
  have e := card_erase_of_mem (show z ∈ out R W y from mem_filter.mpr ⟨zw,yz⟩)
  exact ⟨x,xw,y,yw,z,zw,xy,xz,yz,by omega,by omega,
    le_trans (by omega : 2*q ≤ ((out R W y).erase z).card) (card_le_card subset_union_right)⟩

#print axioms count_bound
#print axioms high_bound
#print axioms tally
#print axioms fork
#print axioms double_star
end SumnerLowDegree.Sharp
