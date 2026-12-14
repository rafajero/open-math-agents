import TurnCases
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {c d k : ℕ}

/-- Every odd index can be paired with the preceding even index
    unless the latter already contributes to lost. -/
theorem parityBill (s : Finset (Fin c)) :
    2*(∑ i ∈ s, 2*((i.val+1)/2)) ≤ 2*(∑ i ∈ s, i.val)+s.card+
      (∑ i ∈ s, (lost true s i).card) := by
  let O := s.filter fun i => i.val%2=1
  let E := s \ O
  let R := O.filter fun i => (lost true s i).card=0
  let pred := fun i : Fin c => (⟨i.val-1,by omega⟩ : Fin c)
  have rle : R.card ≤ E.card := by
    apply card_le_card_of_injOn pred
    · intro i hi
      obtain ⟨o,z⟩ := mem_filter.mp hi
      have odd := (mem_filter.mp o).2
      have e : (pred i).val+1=i.val := by dsimp [pred];omega
      refine mem_sdiff.mpr ⟨?_,fun x => ?_⟩
      · by_contra bad
        have v : pred i ∈ lost true s i := mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_univ _,bad⟩,.inl e⟩
        exact (card_pos.mpr ⟨pred i,v⟩).ne' z
      have := (mem_filter.mp x).2
      omega
    intro i hi j hj eq
    have := (mem_filter.mp (mem_filter.mp hi).1).2
    have := (mem_filter.mp (mem_filter.mp hj).1).2
    have t := congrArg Fin.val eq
    dsimp [pred] at t
    exact Fin.ext (by omega)
  have extra : (O \ R).card ≤ ∑ i ∈ s, (lost true s i).card := by
    have sub : O \ R ⊆ s := sdiff_subset.trans (filter_subset _ _)
    have b : (∑ _i ∈ O \ R, 1) ≤ ∑ i ∈ O \ R, (lost true s i).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨o,n⟩ := mem_sdiff.mp hi
      have h : (lost true s i).card ≠ 0 := fun v => n (mem_filter.mpr ⟨o,v⟩)
      omega
    simp only [sum_const,smul_eq_mul,mul_one] at b
    exact b.trans (sum_le_sum_of_subset sub)
  have a : E.card+O.card=s.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have b : (O \ R).card+R.card=O.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have eq : (∑ i ∈ s, 2*((i.val+1)/2)) = (∑ i ∈ s, i.val)+O.card := by
    unfold O
    rw [card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  omega

theorem floorGain (s : Finset (Fin c)) {j : ℕ} (ne : s.Nonempty)
    (high : ∀ i ∈ s, 0 < i.val)
    (occ : 2*c+4*j ≤ 3*s.card+4*d+2) : Gain true s j d := by
  have pos : 0 < ∑ i ∈ s, (lost true s i).card := by
    obtain ⟨x,hx,le⟩ := s.exists_min_image Fin.val ne
    have := high x hx
    let y := (⟨x.val-1,by omega⟩ : Fin c)
    have edge : y.val+1=x.val := by dsimp [y];omega
    have hy : y ∉ s := fun h => by have := le y h;omega
    have yy : y ∈ lost true s x := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,hy⟩,.inl edge⟩
    exact (card_pos.mpr ⟨y,yy⟩).trans_le (single_le_sum (f:=fun i => (lost true s i).card)
      (fun i _ => Nat.zero_le _) hx)
  have := parityBill s
  have := indexBudget s
  have mul := Nat.mul_le_mul_left s.card occ
  simp only [Nat.mul_add,Nat.mul_left_comm s.card 2,Nat.mul_left_comm s.card 3,
    Nat.mul_left_comm s.card 4,Nat.mul_comm s.card 2] at mul
  unfold Gain
  omega

theorem rounded (u : Fin d → Fin c) (many : 2*c ≤ 3*(univ.image u).card+2) :
    TurnTest true u := by
  intro J ne
  have jd : J.card ≤ d := by simpa using card_le_univ J
  by_cases low : ∃ i ∈ J.image u, i.val+2*J.card ≤ 2*d+2
  · exact .inl low
  have sub : univ.image u ⊆ J.image u ∪ (univ \ J).image u := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    by_cases t : z ∈ J
    · exact mem_union_left _ (mem_image_of_mem u t)
    exact mem_union_right _ (mem_image_of_mem u (mem_sdiff.mpr ⟨hz,t⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  have b : ((univ \ J).image u).card ≤ d-J.card := by
    apply card_image_le.trans
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  right
  refine ⟨J.image u,Subset.rfl,floorGain _ (ne.image u) ?_ (by omega)⟩
  intro i h
  have t : ¬ i.val+2*J.card ≤ 2*d+2 := fun a => low ⟨i,h,a⟩
  omega

theorem roundedBound {V : Type} [Fintype V] (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (e : Fin k ≃ (Fin c ⊕ Fin d)) (u : Fin d → Fin c)
    (hc : 0 < c) (many : 2*c/3 ≤ (univ.image u).card)
    (arcs : ∀ x y, T.Adj x y → CombEdge u (e x) (e y)) : ContainsSubdigraph D T :=
  turns D hk chi T (fromTest T e u hc (rounded u (by omega)) arcs)
#print axioms parityBill
#print axioms floorGain
#print axioms rounded
#print axioms roundedBound
end BurrP1.Twin.Spine
