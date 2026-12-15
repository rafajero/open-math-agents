import BNPaint
/- BO. A charged path in a single orientation, with no branch requirement. -/
namespace BurrP1.Twin.Spine.Multi
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c m : ℕ}
set_option maxHeartbeats 3500000

include ori in
theorem chargedRank (room : c≤2*m+2)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ (f : V → ℕ) (v : V), c ≤ f v ∧ Valid (Thirteen.flip A) univ (fun _ => 0) 0 f ∧
      ∀ x, 0 < f x → ∃ q, q < f x ∧
        2*m+1+Terminal.debit A f q x ≤ 2*(inc A (pool f q) x).card+q := by
  let r := c+4
  have hr : 4 ≤ r := by unfold r;omega
  obtain ⟨f,peak⟩ := Fresh.seed A ori r 0 m
  by_cases has : ∃ v, c ≤ f v
  · obtain ⟨v,hv⟩ := has
    refine ⟨f,v,hv,peak.1.path,?_⟩
    intro x hx
    obtain ⟨q,_,b,h⟩ := Fresh.bill A peak hr x hx
    exact ⟨q,b,h⟩
  push Not at has
  have bound (v) : f v < r := by have := has v;unfold r;omega
  let F := Mark f
  let B := univ.filter fun v => f v=0
  let E (x) := out A F x ∪ inc A F x
  let p (x : V) : Fin (2*m+1) := ⟨f x-1, by have := has x;omega⟩
  let lift (i : Fin (2*m+1)) : Fin (2*(m+1)+1) := ⟨i.val,by omega⟩
  let w := lift ∘ p
  have liftInj : Function.Injective lift := fun _ _ h => Fin.ext (congrArg (fun i : Fin (2*(m+1)+1) => i.val) h)
  have low (y) (pos : 0<f y) (_ : f y<r) : (w y).val+1=f y := by
    change f y-1+1=f y
    omega
  have diff (x) (hx : x∈F) (y) (hy : y∈F) (e : A x y) : p x ≠ p y := by
    intro eq
    have px := (mem_filter.mp hx).2
    have py := (mem_filter.mp hy).2
    have same : f x-1=f y-1 := congrArg Fin.val eq
    exact peak.1.low _ _ e px (by have := bound x;omega) (by omega)
  have cost (x) (hx : x∈B) :
      2*(inc A B x).card + (∅ : Finset V).card + ((E x).image p).card ≤ 2*m := by
    obtain ⟨q,_,limit,pay⟩ := Fresh.earlyFee A ori peak hr w low x (mem_filter.mp hx).2
    let S := inc A (High f q) x
    let T := out A (Rich.Low f q) x ∪ inc A (Rich.Low f q) x
    have sub : E x ⊆ T ∪ S := by
      intro y hy
      rcases mem_union.mp hy with h|h
      · obtain ⟨mem,e⟩ := mem_filter.mp h
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_univ _,(mem_filter.mp mem).2,limit _ e (bound y)⟩,e⟩))
      obtain ⟨mem,e⟩ := mem_filter.mp h
      by_cases l : f y≤q
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_univ _,(mem_filter.mp mem).2,l⟩,e⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,e⟩)
    have colors := card_le_card (image_mono (f:=p) sub)
    rw [image_union (s₁:=T)] at colors
    have col := colors.trans (card_union_le _ _)
    have cs : (T.image p).card=(T.image w).card := by
      unfold w
      rw [← image_image,card_image_of_injective _ liftInj]
    have im := card_image_le (s:=S) (f:=p)
    have dis : Disjoint (inc A B x) S := by
      apply Finset.disjoint_left.mpr
      intro y by' sy
      have := (mem_filter.mp (mem_filter.mp by').1).2
      have := (mem_filter.mp (mem_filter.mp sy).1).2
      omega
    have part : inc A B x ∪ S ⊆ inc A (pool f q) x := by
      apply union_subset
      · apply filter_subset_filter
        intro y hy
        exact mem_filter.mpr ⟨mem_univ _,.inl (mem_filter.mp hy).2⟩
      apply filter_subset_filter
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _,.inr (mem_filter.mp hy).2⟩
    have count := card_le_card part
    rw [card_union_of_disjoint dis] at count
    change 2*_+(T.image w).card ≤ 2*m+S.card at pay
    rw [card_empty]
    omega
  have dis : Disjoint B F := by
    apply Finset.disjoint_left.mpr
    intro x xb xf
    have := (mem_filter.mp xb).2
    have := (mem_filter.mp xf).2
    omega
  obtain ⟨g,_,pg⟩ := biPaint (fromRel A) (m:=m) dis (inc A B) (fun _ => ∅) E p cost
    (by
      intro x hx y hy e
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact .inr (.inl (mem_filter.mpr ⟨hx,a⟩))
      exact .inl (mem_filter.mpr ⟨hy,a⟩))
    (by
      intro x hx y hy e
      right;right
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,a⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hy,a⟩))
    (by
      intro x hx y hy e
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact diff x hx y hy a
      exact (diff y hy x hx a).symm)
  have all (x) : x ∈ B ∪ F := by
    by_cases h : f x=0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have col : (fromRel A).Colorable (2*m+1) :=
    ⟨Coloring.mk g (fun {x y} e => pg _ (all x) _ (all y) e)⟩
  have : 2*m+2 ≤ 2*m+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega
#print axioms chargedRank
end BurrP1.Twin.Spine.Multi

namespace BurrP1.Twin.Spine.Multi
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c m : ℕ}
set_option maxHeartbeats 2500000

/- The suffix after position i contributes one unit per internal sender,
since every such sender appears in the debit. -/
include ori in
theorem suffixCost {f : V → ℕ} {p : Fin c → V} (i : Fin c)
    (r : ∀ j, f (p j) + j.val = c)
    (pay : ∃ q, q < f (p i) ∧
      2*m+1+Terminal.debit A f q (p i) ≤ 2*(inc A (pool f q) (p i)).card + q) :
    2*m+2 ≤ 2*(inc A univ (p i) \ univ.image p).card+c+i.val := by
  obtain ⟨q,lt,fee⟩ := pay
  let B := univ.image p
  let I := inc A (pool f q) (p i)
  let D := (I ∩ B).filter fun v => f v < f (p i)
  let L := univ.filter fun j : Fin c => j.val < i.val
  let K := univ.filter fun j : Fin c => i.val<j.val ∧ j.val<c-q
  have lc : (L.image p).card ≤ i.val := by
    apply card_image_le.trans
    simpa using width L 0 i.val (fun j hj => ⟨by omega,(mem_filter.mp hj).2⟩)
  have kc : K.card ≤ c-q-(i.val+1) :=
    width K (i.val+1) (c-q) (fun j hj => (mem_filter.mp hj).2)
  have info (v) (hv : v∈D) : q<f v ∧ A v (p i) := by
    obtain ⟨h,_⟩ := mem_filter.mp hv
    obtain ⟨u,b⟩ := mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    obtain ⟨mem,e⟩ := mem_filter.mp u
    have := r j
    have := (mem_filter.mp mem).2
    exact ⟨by omega,e⟩
  have dc : D.card ≤ K.card := by
    apply le_trans _ (card_image_le (f:=p))
    apply card_le_card
    intro v hv
    have e := (info v hv).1
    obtain ⟨h,l⟩ := mem_filter.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_inter.mp h).2
    have := r i;have := r j
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩)
  have discount : D.card ≤ Terminal.debit A f q (p i) := by
    apply card_le_card
    intro v hv
    obtain ⟨a,e⟩ := info v hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,e⟩,
      (mem_filter.mp hv).2.le⟩
  have sub : I ∩ B ⊆ L.image p ∪ D := by
    intro v h
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_inter.mp h).2
    rcases lt_trichotomy j.val i.val with l|eq|g
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,l⟩))
    · have e := (mem_filter.mp (mem_inter.mp h).1).2
      rw [Fin.ext eq] at e
      exact False.elim (ori _ _ e e)
    have := r i;have := r j
    exact mem_union_right _ (mem_filter.mpr ⟨h,by omega⟩)
  have total := (card_le_card sub).trans (card_union_le _ _)
  have part := card_sdiff_add_card_inter I B
  have ext := card_le_card (show I \ B ⊆ inc A univ (p i) \ B from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  have := r i
  change 2*m+1+Terminal.debit A f q (p i) ≤ 2*I.card+q at fee
  change 2*m+2 ≤ 2*(inc A univ (p i) \ B).card+c+i.val
  omega

include ori in
theorem chargedPath (hc : 0<c) (room : c≤2*m+2)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ p : Fin c → V, Function.Injective p ∧
      (∀ i j, i.val+1=j.val → A (p i) (p j)) ∧
      ∀ i, 2*m+2 ≤ 2*(inc A univ (p i) \ univ.image p).card+c+i.val := by
  obtain ⟨f,v,big,path,pay⟩ := chargedRank A ori room chi
  obtain ⟨q,_,h,e⟩ := traceRank _ _ _ _ path (f v-1) v (by omega)
  let p := fun i : Fin c => q (c-1-i.val)
  have r (i : Fin c) : f (p i) + i.val = c := by
    unfold p
    rw [h _ (by omega)]
    omega
  refine ⟨p,?_,?_,fun i => suffixCost A ori i r (pay _ (by have := r i;omega))⟩
  · intro i j eq
    have z := r i
    rw [eq] at z
    have := r j
    exact Fin.ext (by omega)
  intro i j a
  unfold p
  rw [show c-1-i.val=c-1-j.val+1 by omega]
  exact e _ (by omega)

#print axioms suffixCost
#print axioms chargedPath
end BurrP1.Twin.Spine.Multi
