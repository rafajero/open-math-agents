import Mathlib.Algebra.Order.BigOperators.Group.Finset
/- P79. No partition by supports of pairwise disjoint rows.
   This abstract lemma only needs the sizes of the supports and rows. -/
namespace E628.Six79
open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {J : Finset α} {F : α → Finset β} {s : α → β} {b : β}
def support (J : Finset α) (F : α → Finset β) (z : β) :=
  J.filter fun i => z ∈ F i

omit [DecidableEq α] in
theorem smallImage
    (n : J.card ≤ 11)
    (three : ∀ i ∈ J, 3 ≤ (support J F (s i)).card)
    (propagate : ∀ i ∈ J, ∀ j ∈ J, s i ∈ F j → s j = s i) :
    (J.image s).card ≤ 3 := by
  have h : 3 * (J.image s).card ≤ J.card := by
    calc
      _ = ∑ _z ∈ J.image s, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ z ∈ J.image s, (J.filter fun i => s i = z).card := by
        apply sum_le_sum
        intro z hz
        obtain ⟨i,m,rfl⟩ := mem_image.mp hz
        apply (three i m).trans
        apply card_le_card
        intro j hj
        obtain ⟨u,v⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨u,propagate i m j u v⟩
      _ = _ := (card_eq_sum_card_fiberwise (f:=s) (s:=J) (t:=J.image s) (fun i m => mem_image_of_mem s m)).symm
  omega

theorem noBlocks (n : J.card ≤ 11)
    (row : ∀ i ∈ J, (F i).card = 4) (special : (support J F b).card = 5)
    (degree : ∀ z ∈ J.biUnion F, 3 ≤ (support J F z).card)
    (own : ∀ i ∈ J, s i ∈ F i)
    (propagate : ∀ i ∈ J, ∀ j ∈ J, s i ∈ F j → s j = s i)
    (one : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → s i = s j →
      ∀ z ∈ F i, z ∈ F j → z = s i) : False := by
  have three := smallImage n (F:=F) (s:=s)
    (fun i m => degree _ (mem_biUnion.mpr ⟨i,m,own i m⟩)) propagate
  have inj : ∀ z, z ∉ J.image s → Set.InjOn s (↑(support J F z) : Set α) := by
    intro z out i hi j hj eq
    obtain ⟨m,u⟩ := mem_filter.mp hi
    obtain ⟨l,v⟩ := mem_filter.mp hj
    by_contra ne
    exact out (mem_image.mpr ⟨i,m,(one i m j l ne eq z u v).symm⟩)
  have bound : ∀ z, z ∉ J.image s → (support J F z).card ≤ 3 := by
    intro z out
    rw [← card_image_of_injOn (inj z out)]
    exact (card_le_card (image_subset_image (filter_subset _ _))).trans three
  have inside : b ∈ J.image s := by
    by_contra h
    have := bound b h
    omega
  obtain ⟨i,m,e⟩ := mem_image.mp inside
  have name : ∀ j ∈ support J F b, s j = b := by
    intro j hj
    obtain ⟨l,t⟩ := mem_filter.mp hj
    exact (propagate i m j l (e.symm ▸ t)).trans e
  let L := (J.biUnion F) \ J.image s
  have mult : 15 ≤ L.card := by
    let T := support J F b
    let R := fun j => (F j).erase b
    have dis : (↑T : Set α).PairwiseDisjoint R := by
      intro j hj w hw ne
      apply disjoint_left.mpr
      intro z hz hy
      have u := one j (mem_filter.mp hj).1 w (mem_filter.mp hw).1 ne
        ((name j hj).trans (name w hw).symm) z (mem_erase.mp hz).2 (mem_erase.mp hy).2
      exact (mem_erase.mp hz).1 (u.trans (name j hj))
    have sub : T.biUnion R ⊆ L := by
      intro z hz
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hz
      obtain ⟨l,_⟩ := mem_filter.mp hj
      obtain ⟨a,d⟩ := mem_erase.mp h
      refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,l,d⟩,?_⟩
      rintro e'
      obtain ⟨w,hw,rfl⟩ := mem_image.mp e'
      exact a ((propagate w hw j l d).symm.trans (name j hj))
    apply le_trans _ (card_le_card sub)
    rw [card_biUnion dis]
    have ct : T.card = 5 := special
    calc
      15 = ∑ _j ∈ T, 3 := by simp [ct]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        obtain ⟨u,v⟩ := mem_filter.mp hj
        simp [R,card_erase_of_mem v,row j u]
  have total : 3 * L.card ≤ J.card * 4 := by
    calc
      _ = ∑ _z ∈ L, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ z ∈ L, (support J F z).card :=
        sum_le_sum fun z hz => degree z (mem_sdiff.mp hz).1
      _ = ∑ z ∈ L, ∑ j ∈ J, if z ∈ F j then 1 else 0 := by
        simp [support,← sum_filter]
      _ = ∑ j ∈ J, ∑ z ∈ L, if z ∈ F j then 1 else 0 := sum_comm
      _ ≤ ∑ _j ∈ J, 4 := by
        apply sum_le_sum
        intro j hj
        simp [← sum_filter]
        rw [← row j hj]
        exact card_le_card fun z hz => (mem_filter.mp hz).2
      _ = _ := by simp
  omega

#print axioms smallImage
#print axioms noBlocks
end E628.Six79
