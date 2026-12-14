import TurnDensity
namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {c d t k : ℕ}

def oddSlot (size : c=2*t+2) (r : Fin t) : Fin c := ⟨2*r.val+3,by omega⟩

theorem oddGain (size : c=2*t+2) (R : Finset (Fin t)) (last : ∃ r ∈ R, r.val+1=t)
    {j : ℕ} (many : t+j ≤ R.card+d) : Gain true (R.image (oddSlot size)) j d := by
  let S := R.image (oddSlot size)
  have inj : Function.Injective (oddSlot size) := by
    intro x y e
    have h := congrArg Fin.val e
    simp only [oddSlot] at h
    exact Fin.ext (by omega)
  have odd (i) (h : i ∈ S) : i.val%2=1 ∧ 3 ≤ i.val := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    simp only [oddSlot];omega
  have pred (i) (h : i ∈ S) :
      ∃ y ∈ lost true S i, 0 < y.val := by
    have := odd i h
    let y : Fin c := ⟨i.val-1,by omega⟩
    have yy : y.val+1=i.val := by unfold y;dsimp;omega
    have ns : y ∉ S := fun w => by have := odd y w;omega
    exact ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ns⟩,.inl yy⟩,by omega⟩
  have more : S.card < ∑ i ∈ S, (lost true S i).card := by
    have h : (∑ _i ∈ S, 1) < ∑ i ∈ S, (lost true S i).card := by
      apply sum_lt_sum
      · intro i hi
        obtain ⟨y,hy,_⟩ := pred i hi
        exact card_pos.mpr ⟨y,hy⟩
      obtain ⟨r,hr,v⟩ := last
      let i := oddSlot size r
      have hi : i ∈ S := mem_image_of_mem _ hr
      have top : i.val+1=c := by simp only [i,oddSlot];omega
      let z : Fin c := ⟨0,by omega⟩
      have ns : z ∉ S := fun w => by have := odd z w;dsimp [z] at this;omega
      have hz : z ∈ lost true S i := mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _,ns⟩,.inr ⟨rfl,top,rfl⟩⟩
      obtain ⟨y,hy,p⟩ := pred i hi
      refine ⟨i,hi,one_lt_card.mpr ⟨y,hy,z,hz,?_⟩⟩
      intro e
      rw [e] at p
      exact Nat.lt_irrefl _ p
    simpa using h
  have sum : (∑ i ∈ S, 2*((i.val+1)/2)) = 2*(∑ r ∈ R, r.val) + R.card*4 := by
    unfold S
    rw [sum_image inj.injOn,mul_sum,← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    simp only [oddSlot];omega
  have mul := Nat.mul_le_mul_left R.card many
  rw [Nat.mul_add,Nat.mul_add] at mul
  have := indexBudget R
  have sc : S.card=R.card := card_image_of_injective _ inj
  change Gain true S j d
  unfold Gain
  rw [sc]
  omega

set_option maxHeartbeats 1200000 in
theorem oddTest (size : c=2*t+2) (u : Fin d → Fin c)
    (loads : ∀ r : Fin t, ∃ z, u z=oddSlot size r) : TurnTest true u := by
  intro J ne
  by_cases low : ∃ i ∈ J.image u, i.val+2*J.card ≤ 2*d+2
  · exact .inl low
  have jd : J.card ≤ d := by simpa using card_le_univ J
  let e := d-J.card
  have et : e < t := by
    obtain ⟨z,hz⟩ := ne
    have stop : ¬ (u z).val+2*J.card ≤ 2*d+2 := fun w => low ⟨u z,mem_image_of_mem _ hz,w⟩
    unfold e;omega
  let R := univ.filter (fun r : Fin t => oddSlot size r ∈ J.image u)
  have sub : univ.image (oddSlot size) ⊆ R.image (oddSlot size) ∪ (univ \ J).image u := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz⟩ := loads r
    by_cases h : z ∈ J
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hr,mem_image.mpr ⟨z,h,hz⟩⟩))
    exact mem_union_right _ (mem_image.mpr ⟨z,mem_sdiff.mpr ⟨mem_univ _,h⟩,hz⟩)
  have inj : Function.Injective (oddSlot size) := by
    intro x y h
    have := congrArg Fin.val h
    simp only [oddSlot] at this
    exact Fin.ext (by omega)
  have n := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at n
  have b : ((univ \ J).image u).card ≤ d-J.card := by
    apply card_image_le.trans
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have many : t+J.card ≤ R.card+d := by omega
  have last : ∃ r ∈ R, r.val+1=t := by
    by_contra bad
    let f := fun r : Fin t => r.val-e
    have ge (r) (h : r ∈ R) : e ≤ r.val := by
      have stop : ¬ (oddSlot size r).val+2*J.card ≤ 2*d+2 :=
        fun w => low ⟨_,(mem_filter.mp h).2,w⟩
      simp only [oddSlot] at stop
      unfold e;omega
    have sm : R.card ≤ (range (t-e-1)).card := by
      apply card_le_card_of_injOn f
      · intro r hr
        have := ge r hr
        have v : r.val+1 ≠ t := fun a => bad ⟨r,hr,a⟩
        apply mem_range.mpr
        unfold f;omega
      intro i hi j hj eq
      have := ge i hi
      have := ge j hj
      unfold f at eq
      exact Fin.ext (by omega)
    rw [card_range] at sm
    unfold e at *
    omega
  right
  refine ⟨R.image (oddSlot size),?_,oddGain size R last many⟩
  intro i h
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hr).2

theorem oddBound {V : Type} [Fintype V] (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (e : Fin k ≃ (Fin c ⊕ Fin d)) (u : Fin d → Fin c)
    (size : c=2*t+2) (loads : ∀ r : Fin t, ∃ z, u z=oddSlot size r)
    (arcs : ∀ x y, T.Adj x y → CombEdge u (e x) (e y)) : ContainsSubdigraph D T :=
  turns D hk chi T (fromTest T e u (by omega) (oddTest size u loads) arcs)
#print axioms oddGain
#print axioms oddTest
#print axioms oddBound
end BurrP1.Twin.Spine
