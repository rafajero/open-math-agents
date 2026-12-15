import BEUnion
/- BF, cobrança da origem. Adaptação de AYTop e BCCharge. -/
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d m t s : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r : Fin c} {p : Fin c → V} {Q : Finset V}
open Nine Reach Rebook

set_option maxHeartbeats 5200000 in
/-- A origem não tem posições posteriores. Se o corte é inferior ao posto
de w, o antecessor imediato fica fora da conta de emissores. -/
theorem topPlus (ori : ∀ x y,A x y → ¬ A y x)
    (full : Unified.Full A m f) (bd : c+d=m+2) (b : Loose A f s r p w)
    (st : Stock A f r p w t Q) (i : Fin c) (last : i.val+1=c)
    (cost : r.val+s<c+2*t+2) :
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
    have pay := Rebook.charged b st bd cut (by omega : 0<q) cert c 0 ct
    have zero : (Q.filter fun x => f (p i)<f x)=∅ := by
      apply eq_empty_of_forall_notMem
      intro x h
      obtain ⟨a,e⟩ := mem_filter.mp h
      have := st.before x a
      rcases (show r.val≤ i.val by omega).eq_or_lt with eq|lt
      · rw [Fin.ext eq] at this;omega
      have := b.mono _ _ lt
      omega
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
  have stt := st.size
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
    have bill := cert.2 pos
    change 2*m+1+_ ≤ 2*I.card+_ at bill
    have debit := Rebook.discount b i q
    split at ct <;> omega
  have bill := cert.1.1.1
  change 2*m+1 ≤ 2*I.card+q at bill
  split at ct <;> omega

#print axioms topPlus
end BurrP1.Twin.Spine.Packing
