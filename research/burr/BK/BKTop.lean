import BJGroup
/- BK. Se as reservas precedem o antecessor de i, o posto do antecessor
   não é cobrado. Para o corte alto usa-se a segunda conta de PairStage. -/
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach Rebook
variable {s : ℕ}
variable {Q : Finset V}
theorem chargePrev (ori : ∀ x y,A x y → ¬ A y x) (b : Loose A f s r p w)
    (positive : ∀ x∈Q, 0<f x) (fresh : ∀ x∈Q, ∀ j, f x≠f (p j))
    (injQ : Set.InjOn f Q)
    {i : Fin c} (bd : c+d=m+2) (cut : q<f (p i)) (pos : 0<q)
    (cert : PairStage.Bill A m f (p i) q (Terminal.debit A f q (p i)))
    (j : Fin c) (ji : j.val+1=i.val) (early : ∀ x∈Q, f x<f (p j))
    (N B : ℕ) (cnt : let I := inc A (pool f q) (p i)
      I.card + N ≤ (I \ insert w (univ.image p)).card+c+(backers A f p i q).card+B) :
    2*d+2*N ≤ 2*(inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card+
      1+f (p i)+2*B+2*(Q.filter fun x => f (p i)<f x).card := by
  let H := f (p i)
  let D := backers A f p i q
  let I := inc A (pool f q) (p i)
  let U := insert w (univ.image p)
  let L := (I ∩ Q).filter fun x => f x<H
  let T := Q.filter fun x => H<f x
  let E := inc A univ (p i) \ (U ∪ Q)
  have part : I \ U ⊆ E ∪ L ∪ T := by
    intro x hx
    obtain ⟨a,u⟩ := mem_sdiff.mp hx
    by_cases y : x∈Q
    · rcases lt_or_gt_of_ne (fresh x y i) with l|l
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨a,y⟩,l⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨y,l⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp a).2⟩,fun h => (mem_union.mp h).elim u y⟩))
  have ext : (I \ U).card ≤ E.card+L.card+T.card := by
    have := (card_le_card part).trans (card_union_le _ _)
    have := card_union_le E L
    omega
  have info (x) (hx : x∈L) : x∈Q ∧ q<f x ∧ f x<H ∧ A x (p i) := by
    obtain ⟨h,l⟩ := mem_filter.mp hx
    obtain ⟨e,v⟩ := mem_inter.mp h
    obtain ⟨a,z⟩ := mem_filter.mp e
    exact ⟨v,(mem_filter.mp a).2.resolve_left (positive x v).ne',l,z⟩
  have rankD (j) (hj : j∈D) : q<f (p j) ∧ f (p j)<H ∧ A (p j) (p i) := by
    obtain ⟨l,h,a⟩ := (mem_filter.mp hj).2
    exact ⟨h,b.mono _ _ l,a⟩
  let M := D.image p ∪ L
  have dis : Disjoint (D.image p) L := by
    apply Finset.disjoint_left.mpr
    intro z hz zl
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact fresh _ (info _ zl).1 j rfl
  have mc : M.card=D.card+L.card := by
    unfold M;rw [card_union_of_disjoint dis,card_image_of_injective _ (Function.Injective.of_comp b.inj : Function.Injective p)]
  have inj : Set.InjOn f M := by
    intro x hx y hy e
    rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with g|g
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp g
      exact congrArg p (b.inj e)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (fresh _ (info _ g).1 i e.symm).elim
    · obtain ⟨i,_,rfl⟩ := mem_image.mp g
      exact (fresh _ (info _ h).1 i e).elim
    exact injQ (info _ h).1 (info _ g).1 e
  have mid (x) (hx : x∈M) : q<f x ∧ f x<H ∧ A x (p i) := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h;exact rankD j hj
    exact (info _ h).2
  have debit : M.card ≤ Terminal.debit A f q (p i) := by
    apply card_le_card;intro x hx
    obtain ⟨hi,lo,a⟩ := mid _ hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,a⟩,lo.le⟩
  have prev : f (p j)<H := b.mono _ _ (by omega)
  have bound : M.image f ⊆ Ioo q (f (p j)) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    apply mem_Ioo.mpr
    refine ⟨(mid x hx).1,?_⟩
    rcases mem_union.mp hx with h|h
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨lt,_,edge⟩ := (mem_filter.mp hk).2
      have ne : k≠j := by
        rintro rfl
        exact ori _ _ edge (b.path k i ji)
      exact b.mono _ _ (by omega)
    exact early x (info x h).1
  have len := card_le_card bound
  rw [card_image_of_injOn inj,Nat.card_Ioo] at len
  have lo : (both A f q (p i)).image f ⊆ Icc 1 q := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have h : x∈Rich.Low f q := by
      rcases mem_union.mp hx with h|h <;> exact (mem_filter.mp h).1
    exact mem_Icc.mpr (mem_filter.mp h).2
  have cap := card_le_card lo
  rw [Nat.card_Icc] at cap
  change I.card + N ≤ (I \ U).card+c+D.card+B at cnt
  have bill := cert.1.2 pos
  change 2*m+1+_ ≤ 2*I.card+_ at bill
  have pair : 2*m+2 ≤ 2*I.card+q := cert.2
  change q<H at cut
  change 2*d+2*N ≤ 2*E.card+1+H+2*B+2*T.card
  by_cases hq : q<f (p j) <;> omega

#print axioms chargePrev

set_option maxHeartbeats 5200000 in
/-- A origem não tem posições posteriores. Se o corte é inferior ao posto
de w, o antecessor imediato fica fora da conta de emissores. -/
theorem topPrev (ori : ∀ x y,A x y → ¬ A y x)
    (full : PairStage.Full A m f) (bd : c+d=m+2) (b : Loose A f s r p w)
    (i : Fin c) (last : i.val+1=c) (j : Fin c) (ji : j.val+1=i.val)
    (size : Q.card=t) (positive : ∀ x∈Q, 0<f x)
    (fresh : ∀ x∈Q, ∀ j, f x≠f (p j)) (injQ : Set.InjOn f Q)
    (early : ∀ x∈Q, f x<f (p j))
    (cost : r.val+s<c+2*t+3) :
    d ≤ (inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card + t := by
  obtain ⟨q,cut,cert⟩ := full _ (b.pos i)
  have wh := b.wh
  have wp := b.wp
  let T := univ.filter fun j : Fin c => i.val<j.val ∧ A (p j) (p i)
  have empty : T=∅ := eq_empty_of_forall_notMem fun j h => by
    have := (mem_filter.mp h).2.1
    omega
  have ct := later ori b i q
  let I := inc A (pool f q) (p i)
  let U := insert w (univ.image p)
  change I.card+(c-T.card) ≤ (I \ U).card+c+(backers A f p i q).card+
    (if i=r ∨ f w≤q then 0 else 1) at ct
  rw [empty,card_empty,Nat.sub_zero] at ct
  by_cases hq : f w≤q
  · rw [if_pos (Or.inr hq)] at ct
    have pay := chargePrev ori b positive fresh injQ bd cut (by omega : 0<q) cert j ji early c 0 ct
    have zero : (Q.filter fun x => f (p i)<f x)=∅ := by
      apply eq_empty_of_forall_notMem
      intro x h
      obtain ⟨a,e⟩ := mem_filter.mp h
      exact e.asymm ((early x a).trans (b.mono j i (by omega)))
    rw [zero,card_empty] at pay
    have := b.cap i
    omega
  let D := inc A univ (p i) \ (U ∪ Q)
  have sub : I \ U ⊆ D ∪ Q := by
    intro z hz
    by_cases zq : z∈Q
    · exact mem_union_right _ zq
    obtain ⟨iz,nz⟩ := mem_sdiff.mp hz
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp iz).2⟩,fun h => (mem_union.mp h).elim nz zq⟩)
  have ext := (card_le_card sub).trans (card_union_le _ _)
  have small := Ascent.width (backers A f p i q) 0 (i.val-1) (by
    intro j hj
    obtain ⟨lt,_,edge⟩ := (mem_filter.mp hj).2
    have ne : j.val+1≠i.val := fun e => ori _ _ edge (b.path j i e)
    omega)
  change d≤D.card+t
  by_cases pos : 0<q
  · have lo : (both A f q (p i)).image f ⊆ Icc 1 q := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have h : x∈Rich.Low f q := by
        rcases mem_union.mp hx with h|h <;> exact (mem_filter.mp h).1
      exact mem_Icc.mpr (mem_filter.mp h).2
    have low := card_le_card lo
    rw [Nat.card_Icc] at low
    have bill := cert.1.2 pos
    change 2*m+1+_ ≤ 2*I.card+_ at bill
    have debit := Rebook.discount b i q
    split at ct <;> omega
  have bill := cert.1.1.1.1
  change 2*m+1 ≤ 2*I.card+q at bill
  split at ct <;> omega

#print axioms topPrev
end BurrP1.Twin.Spine.Packing
