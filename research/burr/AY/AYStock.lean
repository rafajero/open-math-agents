import AYUpper
namespace BurrP1.Twin.Spine.Rebook
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach
variable {s : ℕ}
/-- Keep one vertex per rank, using only ranks off the new path. -/
structure Stock (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (p : Fin c → V)
    (w : V) (t : ℕ) (Q : Finset V) : Prop where
  size : Q.card=t
  send : ∀ x∈Q, A x w
  pos : ∀ x∈Q, 0<f x
  before : ∀ x∈Q, f x<f (p r)
  fresh : ∀ x∈Q, ∀ j, f x≠f (p j)
  inj : Set.InjOn f Q

omit [Fintype V] [DecidableRel A] in
theorem reserve (b : Loose A f s r p w)
    {P : Fin c → V} (pi : Function.Injective (f ∘ P))
    (j₀ : Fin c) (le : j₀.val≤r.val) (S : Finset (Fin c)) (many : j₀.val+t≤S.card)
    (ok : ∀ j∈S, A (P j) w ∧ 0<f (P j) ∧ f (P j)<f (p j₀)) :
    ∃ Q, Stock A f r p w t Q ∧ ∀ x∈Q, f x<f (p j₀) := by
  let U := S.filter fun j => ∀ i, f (P j)≠f (p i)
  let X := univ.filter fun i : Fin c => i.val<j₀.val
  have sub : (S \ U).image (f ∘ P) ⊆ X.image (f ∘ p) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨js,ju⟩ := mem_sdiff.mp hj
    have ex : ∃ i, f (P j)=f (p i) := by
      by_contra! a; exact ju (mem_filter.mpr ⟨js,a⟩)
    obtain ⟨i,eq⟩ := ex
    have := (ok j js).2.2
    have lt : i.val<j₀.val := by
      rcases lt_trichotomy i.val j₀.val with l|l|l
      · exact l
      · rw [Fin.ext l] at eq;omega
      have := b.mono _ _ l;omega
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lt⟩,eq.symm⟩
  have ct := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ pi] at ct
  have := Ascent.width X 0 j₀.val fun j h => ⟨by omega,(mem_filter.mp h).2⟩
  have := card_sdiff_add_card_eq_card (show U⊆S from filter_subset _ _)
  obtain ⟨Z,zs,zc⟩ := exists_subset_card_eq (s:=U) (n:=t) (by omega)
  have mem (j) (h : j∈Z) := mem_filter.mp (zs h)
  have early (x) (hx : x∈Z.image P) : f x<f (p j₀) := by
    obtain ⟨j,h,rfl⟩ := mem_image.mp hx;exact (ok j (mem j h).1).2.2
  refine ⟨Z.image P,⟨?_,?_,?_,?_,?_,?_⟩,early⟩
  · rw [card_image_of_injective _ (Function.Injective.of_comp pi : Function.Injective P),zc]
  · intro x hx;obtain ⟨j,h,rfl⟩ := mem_image.mp hx;exact (ok j (mem j h).1).1
  · intro x hx;obtain ⟨j,h,rfl⟩ := mem_image.mp hx;exact (ok j (mem j h).1).2.1
  · intro x hx
    have := early x hx
    rcases le.eq_or_lt with e|e
    · rwa [Fin.ext e] at this
    exact this.trans (b.mono _ _ e)
  · intro x hx;obtain ⟨j,h,rfl⟩ := mem_image.mp hx;exact (mem j h).2
  intro x hx y hy eq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact congrArg P (pi eq)

variable {Q : Finset V}
/- A reserved rank above the target displaces one unit of its possible height. -/
omit [Fintype V] [DecidableRel A] in
theorem gaps (b : Loose A f s r p w) (st : Stock A f r p w t Q)
    (i : Fin c) (lo : i.val<r.val) :
    f (p i)+(Q.filter fun x => f (p i)<f x).card+(r.val-i.val)≤f (p r) := by
  let R := Q.filter fun x => f (p i)<f x
  let X := univ.filter fun j : Fin c => i.val≤j.val ∧ j.val<r.val
  have ct : X.card=r.val-i.val := by
    have eq : X.image Fin.val = Ico i.val r.val := by
      ext n
      constructor
      · intro h; obtain ⟨k,hk,rfl⟩ := mem_image.mp h; exact mem_Ico.mpr (mem_filter.mp hk).2
      intro h;obtain ⟨a,c'⟩ := mem_Ico.mp h
      exact mem_image.mpr ⟨⟨n,by omega⟩,mem_filter.mpr ⟨mem_univ _,a,c'⟩,rfl⟩
    rw [←card_image_of_injective _ Fin.val_injective,eq,Nat.card_Ico]
  have dis : Disjoint (R.image f) (X.image (f ∘ p)) := by
    apply Finset.disjoint_left.mpr
    intro z h e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨k,_,v⟩ := mem_image.mp e
    exact st.fresh j (mem_filter.mp hj).1 k v.symm
  have sub : R.image f ∪ X.image (f ∘ p) ⊆ Ico (f (p i)) (f (p r)) := by
    intro z h;apply mem_Ico.mpr
    rcases mem_union.mp h with e|e
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp e
      exact ⟨(mem_filter.mp hx).2.le,st.before x (mem_filter.mp hx).1⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    obtain ⟨l,h⟩ := (mem_filter.mp hj).2
    refine ⟨?_,b.mono _ _ h⟩
    rcases l.eq_or_lt with l|l
    · rw [Fin.ext l];exact le_rfl
    exact (b.mono _ _ l).le
  have sz := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ b.inj,ct,
    card_image_of_injOn (show Set.InjOn f R from st.inj.mono (filter_subset _ _)),Nat.card_Ico] at sz
  change f (p i)+R.card+_≤_
  have := b.mono _ _ lo
  omega

#print axioms reserve
#print axioms gaps

end BurrP1.Twin.Spine.Rebook
