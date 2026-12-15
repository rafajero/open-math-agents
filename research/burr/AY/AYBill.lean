import AYStock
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
variable {Q : Finset V}
theorem charged (b : Loose A f s r p w) (st : Stock A f r p w t Q)
    {i : Fin c} (bd : c+d=m+2) (cut : q<f (p i)) (pos : 0<q)
    (cert : Bill A m f (p i) q (Terminal.debit A f q (p i)))
    (N B : ℕ) (cnt : let I := inc A (pool f q) (p i)
      I.card + N ≤ (I \ insert w (univ.image p)).card+c+(backers A f p i q).card+B) :
    2*d+2*N ≤ 2*(inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card+
      2+f (p i)+2*B+2*(Q.filter fun x => f (p i)<f x).card := by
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
    · rcases lt_or_gt_of_ne (st.fresh x y i) with l|l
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
    exact ⟨v,(mem_filter.mp a).2.resolve_left (st.pos x v).ne',l,z⟩
  have rankD (j) (hj : j∈D) : q<f (p j) ∧ f (p j)<H ∧ A (p j) (p i) := by
    obtain ⟨l,h,a⟩ := (mem_filter.mp hj).2
    exact ⟨h,b.mono _ _ l,a⟩
  let M := D.image p ∪ L
  have dis : Disjoint (D.image p) L := by
    apply Finset.disjoint_left.mpr
    intro z hz zl
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact st.fresh _ (info _ zl).1 j rfl
  have mc : M.card=D.card+L.card := by
    unfold M;rw [card_union_of_disjoint dis,card_image_of_injective _ (Function.Injective.of_comp b.inj : Function.Injective p)]
  have inj : Set.InjOn f M := by
    intro x hx y hy e
    rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with g|g
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp g
      exact congrArg p (b.inj e)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (st.fresh _ (info _ g).1 i e.symm).elim
    · obtain ⟨i,_,rfl⟩ := mem_image.mp g
      exact (st.fresh _ (info _ h).1 i e).elim
    exact st.inj (info _ h).1 (info _ g).1 e
  have mid (x) (hx : x∈M) : q<f x ∧ f x<H ∧ A x (p i) := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h;exact rankD j hj
    exact (info _ h).2
  have debit : M.card ≤ Terminal.debit A f q (p i) := by
    apply card_le_card;intro x hx
    obtain ⟨hi,lo,a⟩ := mid _ hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,a⟩,lo.le⟩
  have bound : M.image f ⊆ Ioo q H := by
    intro v hv;obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_Ioo.mpr ⟨(mid x hx).1,(mid x hx).2.1⟩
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
  have bill := cert.2 pos
  change 2*m+1+_ ≤ 2*I.card+_ at bill
  change q<H at cut
  change 2*d+2*N ≤ 2*E.card+2+H+2*B+2*T.card
  omega

#print axioms charged

end BurrP1.Twin.Spine.Rebook
