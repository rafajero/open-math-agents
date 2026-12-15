import BNOrder
namespace BurrP1.Twin.Spine.Fresh
open Ascent Finset SimpleGraph Thirteen Wide Tier
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A]
  {c m a d t s : ℕ} {f L : V → ℕ} {r : Fin c} {u : Fin d → Wide.Base c}
  {p : Fin c → V} {w : V}

set_option maxHeartbeats 4000000

/-- A entrada de um vértice novo é cobrada apenas nos níveis que
    ainda não estavam congelados quando ele entrou na segunda ordenação. -/
theorem newCost (ori : ∀ x y,A x y → ¬ A y x)
    (st : Layers A (P A f r.val) (C A f r.val) f c m s L)
    (base : Fresh.Base A (lift f L) r p w)
    (low : ∀ i : Fin c,i.val<r.val → 0<f (p i) ∧ L (p i)=0)
    (tip0 : 0<f w ∧ L w=0)
    (lev : ∀ i : Fin c,r.val ≤ i.val → L (p i)=i.val-r.val+1)
    (sz : r.val+a+1=c) (bd : c+d=m+2)
    (i : Fin c) (ir : r.val ≤ i.val) (new : f (p i)=0) :
    2*d+i.val ≤ 2*(inc A univ (p i) \ insert w (univ.image p)).card+a := by
  have hi := lev i ir
  obtain ⟨j,_,ji,pay⟩ := st.bill (p i) new (by omega)
  let B := insert w (univ.image p)
  let J := inc A (zone f L j) (p i) ∩ B
  let D := univ.filter fun l : Fin c => l.val < i.val ∧ p l∈J
  let K := univ.filter fun l : Fin c => i.val<l.val
  have what (l) (hl : l∈D) :
      r.val+j ≤ l.val ∧ l.val < i.val ∧ j<L (p l) ∧ L (p l)≤L (p i) ∧ A (p l) (p i) := by
    obtain ⟨lt,mem⟩ := (mem_filter.mp hl).2
    obtain ⟨hz,e⟩ := mem_filter.mp (mem_inter.mp mem).1
    have h := (mem_filter.mp hz).2
    have rl : r.val ≤ l.val := le_of_not_gt fun a => by have := low l a;omega
    have := lev l rl
    exact ⟨by omega,lt,by omega,by omega,e⟩
  have dc : D.card ≤ i.val-(r.val+j) :=
    width D (r.val+j) i.val fun l h => ⟨(what l h).1,(what l h).2.1⟩
  have kc : K.card≤c-(i.val+1) :=
    width K (i.val+1) c fun l h => ⟨(mem_filter.mp h).2,l.isLt⟩
  have sub : J ⊆ D.image p ∪ K.image p := by
    intro v hv
    obtain ⟨u,b⟩ := mem_inter.mp hv
    obtain ⟨z,e⟩ := mem_filter.mp u
    rcases mem_insert.mp b with eq|mem
    · subst v
      have := (mem_filter.mp z).2
      omega
    obtain ⟨l,_,rfl⟩ := mem_image.mp mem
    rcases lt_trichotomy l.val i.val with lt|eq|gt
    · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,lt,hv⟩))
    · rw [Fin.ext eq] at e
      exact False.elim (ori _ _ e e)
    exact mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,gt⟩))
  have count : J.card≤D.card+K.card :=
    ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add card_image_le card_image_le)
  have discount : D.card≤Terminal.debit A L j (p i) := by
    rw [←card_image_of_injective D base.inj]
    apply card_le_card
    intro v hv
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
    obtain ⟨_,_,pos,le,edge⟩ := what l hl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pos⟩,edge⟩,le⟩
  have part : (inc A (zone f L j) (p i) \ B).card+J.card=(inc A (zone f L j) (p i)).card :=
    card_sdiff_add_card_inter _ _
  have ext := card_le_card (show inc A (zone f L j) (p i) \ B ⊆ inc A univ (p i) \ B from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change 2*d+i.val ≤ 2*(inc A univ (p i) \ B).card+a
  omega
#print axioms newCost
end BurrP1.Twin.Spine.Fresh
