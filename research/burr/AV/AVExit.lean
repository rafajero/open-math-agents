import AVDown
import AVLocal
namespace BurrP1.Twin.Spine.Prefix
open Finset SimpleGraph Wide Notch Tier Nine
open scoped Classical
variable {V : Type} [Fintype V] {c d m l n q L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {r : Fin c} {u : Fin d → Wide.Base c}
variable {f : V → ℕ} {p : Fin c → V} {w : V} {i : Fin c}
set_option maxHeartbeats 3200000

theorem exitBound (ori : ∀ x y, A x y → ¬A y x) (good : Wide.Good A f)
    {x : V} (ne : x≠w) (cut : q<f x) (maxd : ∀ n, Down A f w x n → n≤L) :
    let R := ((out A (Rich.Low f q) x).image f).card
    R ≤ L+(q-f w)+(if A w x then 0 else 1) ∧ (q<f w → R≤L) := by
  let U := (out A (Rich.Low f q) x).image f
  have small (y) (hy : y ∈ out A (Rich.Low f q) x) (dif : y≠w)
      (le : f y≤f w) : f y≤L := by
    obtain ⟨lo,ed⟩ := mem_filter.mp hy
    obtain ⟨po,up⟩ := (mem_filter.mp lo).2
    have h := maxd _ (prepend ed (by omega : f y<f x) ne
      (uptoTip good dif le (n:=f y-1) (by omega)))
    omega
  let Z : Finset ℕ := if A w x then ∅ else {f w}
  have cz : Z.card ≤ if A w x then 0 else 1 := by unfold Z;split <;> simp
  have cover : U ⊆ (Icc 1 L ∪ Ioc (f w) q) ∪ Z := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨lo,ed⟩ := mem_filter.mp hy
    obtain ⟨po,up⟩ := (mem_filter.mp lo).2
    by_cases same : y=w
    · subst y
      exact mem_union_right _ (by simp [Z,ori _ _ ed])
    apply mem_union_left
    by_cases lt : f w<f y
    · exact mem_union_right _ (mem_Ioc.mpr ⟨lt,up⟩)
    exact mem_union_left _ (mem_Icc.mpr ⟨po,small _ hy same (by omega)⟩)
  have count : (Icc 1 L).card=L := by rw [Nat.card_Icc];omega
  constructor
  · have h := (card_le_card cover).trans (card_union_le _ _)
    have h' := card_union_le (Icc 1 L) (Ioc (f w) q)
    rw [count,Nat.card_Ioc] at h'
    change U.card≤_
    omega
  intro less
  rw [← count]
  apply card_le_card
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨po,up⟩ := (mem_filter.mp (mem_filter.mp hy).1).2
  exact mem_Icc.mpr ⟨po,small y hy (by rintro rfl;omega) (by omega)⟩
#print axioms exitBound

noncomputable def prior (p : Fin c → V) (f : V → ℕ) (i : Fin c) (q : ℕ) :=
  univ.filter fun j : Fin c => j.val< i.val-1 ∧ q<f (p j)

omit [Fintype V] [DecidableRel A] in
theorem priorBound (b : Frame A f r p w) (i : Fin c) (q : ℕ) :
    (prior p f i q).card≤ i.val-1 ∧ (prior p f i q).card≤f (p i)-q-2 := by
  let D := prior p f i q
  have cover : D.image (f ∘ p) ⊆ Ioo q (f (p i)-1) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨lt,gt⟩ := (mem_filter.mp hj).2
    let k : Fin c := ⟨j.val+1,by omega⟩
    have kv : k.val=j.val+1 := rfl
    have := b.mono j k (by omega)
    have := b.mono k i (by omega)
    exact mem_Ioo.mpr ⟨gt,by simp only [Function.comp_apply];omega⟩
  have h := card_le_card cover
  rw [card_image_of_injective _ b.base.inj,Nat.card_Ioo] at h
  have h' := Ascent.width D 0 (i.val-1) (fun j hj => ⟨Nat.zero_le _,(mem_filter.mp hj).2.1⟩)
  change D.card≤_ ∧ D.card≤_
  omega
#print axioms priorBound

omit [Fintype V] [DecidableRel A] in
theorem priorShort (i : Fin c) (pos : 0<q) (base : ∀ o : Fin c, o.val=0 → f (p o)=1) :
    (prior p f i q).card≤ i.val-2 := by
  have h := Ascent.width (prior p f i q) 1 (i.val-1) (by
    intro j hj
    obtain ⟨lt,gt⟩ := (mem_filter.mp hj).2
    refine ⟨?_,lt⟩
    by_contra! le
    have := base j (by omega)
    omega)
  omega
#print axioms priorShort
end BurrP1.Twin.Spine.Prefix
