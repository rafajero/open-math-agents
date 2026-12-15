import BHMany
import BHExclude
namespace BurrP1.Twin.Spine.Many
open Finset Wide Tier
open scoped Classical
set_option maxHeartbeats 9000000

theorem rangeIff {b c t G p q : ℕ} (gg : 6≤G) (bt : p+3≤b) (lo : 3*G+1≤t) (hi : t≤3*G+6)
    (budget : p+2≤t) (r : Fin c) (rv : r.val/2=b) (sz : c+p=r.val+b+t+G)
    (u : Fin (t+p) → Wide.Base c) (tt : (tips u).card=t)
    (one : Cross.Single r u) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c)
    (mc : ArcBand.copies u r + q = p) (pos : 1≤q) (used : q<p) :
    Many.Range r u ↔ b+7*p≤14*t+16*G+16*q+22 ∨ b+7*p=14*t+16*G+16*q+24 ∨ b+7*p=14*t+16*G+16*q+25 := by
  constructor
  · intro rg
    by_contra h
    exact Packing.outMany gg bt lo hi budget r rv sz u tt one src mc pos used (by clear * - h;omega) rg
  exact fun h => (Packing.many gg bt lo hi budget r rv sz u tt one src mc pos used h).2
#print axioms rangeIff

theorem included {b c t G p q : ℕ} (gg : 6≤G) (bt : p+3≤b) (lo : 3*G+1≤t) (hi : t≤3*G+6)
    (budget : p+2≤t) (r : Fin c) (rv : r.val/2=b) (sz : c+p=r.val+b+t+G)
    (u : Fin (t+p) → Wide.Base c) (tt : (tips u).card=t)
    (one : Cross.Single r u) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c)
    (mc : ArcBand.copies u r + q = p) (pos : 1≤q) (used : q<p)
    (ok : t≤3*p+9+3*q ∨ b+7*p≤14*t+16*G+16*q+22 ∨ b+7*p=14*t+16*G+16*q+24 ∨ b+7*p=14*t+16*G+16*q+25) : Many.Scope r u := by
  rcases ok with all|small
  · left;left;left;right
    refine ⟨r,fun z j e nz => .inl (one z j e nz),?_⟩
    rw [if_pos src]
    unfold ArcBand.budget
    rw [tt]
    dsimp only
    omega
  exact .inr ⟨src,Packing.many gg bt lo hi budget r rv sz u tt one src mc pos used small⟩
#print axioms included

end BurrP1.Twin.Spine.Many
