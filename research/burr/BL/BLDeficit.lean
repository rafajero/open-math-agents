import BLRestore
namespace BurrP1.Twin.Spine.Rigid
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

theorem tally (ori : ∀ x y,A x y → ¬ A y x) (g : Fin c → V) (w : V) :
    (inc A univ w).card ≤ (univ.filter fun i => A (g i) w).card+
      (inc A univ w \ insert w (univ.image g)).card := by
  let S := univ.filter fun i => A (g i) w
  let B := insert w (univ.image g)
  have h : inc A univ w ∩ B ⊆ S.image g := by
    intro v hv
    obtain ⟨u,k⟩ := mem_inter.mp hv
    rcases mem_insert.mp k with e|e
    · subst v;have g := (mem_filter.mp u).2;exact False.elim (ori _ _ g g)
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact mem_image_of_mem g (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2⟩)
  have := (card_le_card h).trans card_image_le
  have := card_sdiff_add_card_inter (inc A univ w) B
  unfold S B at *
  omega
#print axioms tally

theorem deficit {B G H M s a W : ℕ} {g : Fin c → V} 
    (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : c+(c-r.val-1)≤n)
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (up : DualRank.Upper r u)
    (one : Single r u) (no : ¬Trio.FitsHere A r u)
    (j : Fin c) (je : j.val=r.val+s)
    (prior : (univ.filter fun l => A (g l) w ∧ l.val<j.val).card=r.val+t)
    (bad : (inc A univ w \ insert w (univ.image g)).card < t)
    (total : c+d+H ≤ (univ.filter fun i => A (g i) w).card+r.val/2+
       (inc A univ w \ insert w (univ.image g)).card)

    (x : Fin n) (xe : x.val=r.val+s) (sm : x.val+1<c)
    (eq : r.val/2=B) (sz : c+(d-t)=r.val+B+t+G)
    (hc : d-t+1+H≤B) (mp : 1≤M) (mt : t≤M*(G+H))
    (mg : M*(G+H)≤t+(c-1-x.val)) (gt : a<W)
    (early : (univ.filter fun y : Fin n => x.val<y.val ∧ y.val≤c+2*(t+a)+3 ∧ A (P y) (P x)).card≤a)
    (entry : (c-1-x.val)+W≤(univ.filter fun z : Fin n =>
         x.val+1≤z.val ∧ z.val<c+s ∧ A (P z) (P x)).card) :
    (c-1-x.val)+W-a+(M*(G+H)-t) ≤ (M-1)*(c-1-x.val) := by
  by_contra! win
  let h' := r.val/2-(d-t)-1-H
  have window : Packing.Window r r u s t h' ((c-1-x.val)+W-a) := by
    unfold Packing.Window
    dsimp only
    refine ⟨Nat.le_add_right _ _,by omega,.inr ⟨s,le_rfl,Nat.le_succ _,?_,?_⟩⟩
    · have val : c-(r.val+h'+1+t)=G+H := by clear * - eq sz hc;unfold h';omega
      rw [max_self,val,Nat.sub_self,Nat.sub_zero]
      exact ⟨by omega,.inr ⟨M,mp,mt,by clear * - mg xe;omega,by rw [←xe];exact win⟩⟩
    intro v k ev nk after
    have := one v k ev nk
    omega
  exact BridgeRank.restoreWith ori full bd b len hr rv low same src tt up no j je prior bad total (by omega) window x xe
    (fun L hl => Packing.strongStarts P x hl early entry)
#print axioms deficit
end BurrP1.Twin.Spine.Rigid
