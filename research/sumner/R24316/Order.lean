import Bridge
open Finset
namespace SumnerLowDegree.Sequence
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

def value (f : V → ℕ) (x y : V) : ℕ := if f x < f y ∧ R x y then 1 else 0
def score (U : Finset V) (f : V → ℕ) : ℕ := ∑ x ∈ U, ∑ y ∈ U, value R f x y

theorem move (T : Tour R) (U : Finset V) (f : V → ℕ) (inj : Set.InjOn f U)
    (best : ∀ g : V → ℕ, Set.InjOn g U → score R U g ≤ score R U f)
    {x : V} (hx : x ∈ U) (z : ℕ) (xz : f x ≤ z) :
    (U.filter fun y => f x < f y ∧ f y ≤ z).card ≤
      2*((U.filter fun y => f x < f y ∧ f y ≤ z).filter (R x)).card := by
  classical
  let g (y : V) := if y=x then 2*z+1 else 2*f y
  have gi : Set.InjOn g U := by
    intro y hy w hw eq
    unfold g at eq
    split at eq <;> split at eq <;> first | grind | exact inj hy hw (by omega)
  let A := U.erase x
  have same (i : V) (hi : i ∈ A) (j : V) (hj : j ∈ A) : value R g i j = value R f i j := by
    simp only [value,g,if_neg (mem_erase.mp hi).1,if_neg (mem_erase.mp hj).1]
    simp only [show 2*f i < 2*f j ↔ f i < f j by omega]
  have expand (l : V → ℕ) : score R U l = (∑ i ∈ A, ∑ j ∈ A, value R l i j) +
      ∑ y ∈ A, (value R l x y + value R l y x) := by
    unfold score A
    rw [← sum_erase_add _ _ hx]
    have q (i : V) := sum_erase_add U (value R l i) hx
    conv_lhs => lhs; arg 2; ext i; rw [← q i]
    rw [← q x, sum_add_distrib, sum_add_distrib,show value R l x x=0 by simp [value]]
    omega
  have le := best g gi
  rw [expand,expand, sum_congr (rfl : A=A) (fun i hi => sum_congr (rfl : A=A) (same i hi))] at le
  let L := U.filter fun y => f x < f y ∧ f y ≤ z
  have ls : L ⊆ A := fun y h => mem_erase.mpr
    ⟨fun e => lt_irrefl (f x) (e ▸ (mem_filter.mp h).2.1), (mem_filter.mp h).1⟩
  have q (y : V) (hy : y ∈ A) :
      (if y ∈ L then 1 else 0) + (value R f x y + value R f y x) ≤
      2*(if y ∈ L.filter (R x) then 1 else 0) + (value R g x y + value R g y x) := by
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    have n : f y ≠ f x := fun e => ne (inj m hx e)
    simp only [L, mem_filter,m,true_and,value,g,if_neg ne,if_pos rfl,(T.2 y x ne)]
    split_ifs <;> grind
  have a := sum_le_sum q
  rw [sum_add_distrib, sum_add_distrib (s:=A) (f:=fun y => 2*(if y ∈ L.filter (R x) then 1 else 0)),
    ← mul_sum,← card_filter,← card_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr ls,inter_eq_right.mpr ((filter_subset _ _).trans ls)] at a
  change L.card ≤ 2*(L.filter (R x)).card
  replace le := Nat.le_of_add_le_add_left le
  omega

theorem order [Fintype V] (T : Tour R) (U : Finset V) (pos : 0<U.card) :
    ∃ F : ℕ → V, (∀ i < U.card, F i ∈ U) ∧ Set.InjOn F (range U.card) ∧
     ∀ l i, l < i → i < U.card →
      (Ioc l i).card ≤ 2*((Ioc l i).filter fun j => R (F l) (F j)).card := by
  classical
  let S := (range (U.card*U.card+1)).filter fun n =>
    ∃ f : V → ℕ, Set.InjOn f U ∧ score R U f = n
  have mem (f : V → ℕ) (h : Set.InjOn f U) : score R U f ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),f,h,rfl⟩
    unfold score
    apply sum_le_card_nsmul
    intro i _
    apply le_trans (b:=U.card*1) _ (by omega)
    apply sum_le_card_nsmul
    intro j _
    unfold value; split <;> omega
  have ne : S.Nonempty := by
    let e := Fintype.equivFin V
    exact ⟨_,mem (fun i => (e i).val) (fun _ _ _ _ h => e.injective (Fin.ext h))⟩
  obtain ⟨_,f,hi,hf⟩ := mem_filter.mp (max'_mem S ne)
  have best (g : V → ℕ) (h : Set.InjOn g U) : score R U g ≤ score R U f :=
    hf.symm ▸ le_max' S _ (mem g h)
  let rank (x : V) := (U.filter fun y => f y < f x).card
  have cmp (x y : V) (hx : x ∈ U) (lt : f x < f y) : rank x < rank y := by
    apply card_lt_card
    exact ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,lt_trans (mem_filter.mp h).2 lt⟩,
      fun h => (lt_irrefl (f x)) (mem_filter.mp (h (mem_filter.mpr ⟨hx,lt⟩))).2⟩
  have ri : Set.InjOn rank U := by
    intro x hx y hy e
    rcases lt_trichotomy (f x) (f y) with l|m|r
    · exact (ne_of_lt (cmp x y hx l) e).elim
    · exact hi hx hy m
    exact (ne_of_lt (cmp y x hy r) e.symm).elim
  have eq : U.image rank = range U.card := by
    apply eq_of_subset_of_card_le
    · intro i h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (card_lt_card ⟨filter_subset _ _,fun g => lt_irrefl (f x) (mem_filter.mp (g hx)).2⟩)
    rw [card_range,card_image_of_injOn ri]
  obtain ⟨v,hv⟩ := card_pos.mp pos
  have ex (i : ℕ) : ∃ x ∈ U, i < U.card → rank x=i := by
    by_cases h : i < U.card
    · obtain ⟨x,hx,e⟩ := mem_image.mp (eq.symm ▸ mem_range.mpr h : i ∈ U.image rank)
      exact ⟨x,hx,fun _ => e⟩
    exact ⟨v,hv,fun a => (h a).elim⟩
  choose F fm fr using ex
  have fi : Set.InjOn F (range U.card) := by
    intro i a j b e
    exact (fr i (mem_range.mp a)).symm.trans ((congrArg rank e).trans (fr j (mem_range.mp b)))
  refine ⟨F,fun i _ => fm i,fi,?_⟩
  intro l i li small
  have mono (u v : ℕ) (uv : u<v) (vs : v<U.card) : f (F u) < f (F v) := by
    have a := fr u (by omega)
    have b := fr v vs
    rcases lt_trichotomy (f (F u)) (f (F v)) with h|h|h
    · exact h
    · have := congrArg rank (hi (fm u) (fm v) h); omega
    have := cmp _ _ (fm v) h; omega
  have sub : Ioc l i ⊆ range U.card := fun j h => mem_range.mpr (lt_of_le_of_lt (mem_Ioc.mp h).2 small)
  have same : (Ioc l i).image F = U.filter (fun y => f (F l)<f y ∧ f y ≤ f (F i)) := by
    ext y
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_Ioc.mp hj
      refine mem_filter.mpr ⟨fm j,mono _ _ a (by omega),?_⟩
      rcases b.eq_or_lt with rfl|t
      · exact le_rfl
      exact (mono _ _ t small).le
    intro h
    obtain ⟨u,a,b⟩ := mem_filter.mp h
    have j := mem_range.mp (eq ▸ mem_image_of_mem rank u : rank y ∈ range U.card)
    refine mem_image.mpr ⟨rank y,mem_Ioc.mpr ⟨?_,?_⟩,ri (fm _) u (fr _ j)⟩
    · have := cmp _ _ (fm l) a
      rw [fr _ (by omega)] at this; exact this
    by_contra! g
    have := mono i (rank y) g j
    rw [ri (fm _) u (fr _ j)] at this
    exact b.not_gt this
  have a := move R T U f hi best (fm l) _ (mono l i li small).le
  rw [← same, filter_image,card_image_of_injOn (fi.mono sub),
    card_image_of_injOn (fi.mono ((filter_subset _ _).trans sub))] at a
  exact a

#print axioms move
#print axioms order
end SumnerLowDegree.Sequence
