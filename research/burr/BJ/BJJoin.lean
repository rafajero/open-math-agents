import BJCut
import BJFit
import BJExclude
namespace BurrP1.Twin.Spine.Harvest
open Finset Wide Tier
open scoped Classical
set_option maxHeartbeats 9000000

theorem rangeIff {b c t G p q z : ℕ} (gg : 6≤G) (bt : p+z+1≤b) (lo : 3*(G+z)≤t+2) (hi : t≤3*(G+z))
    (zp : 1≤z) (four : t≤4*G) (budget : p+2*z≤t) (r : Fin c) (rv : r.val/2=b) (sz : c+p=r.val+b+t+G)
    (u : Fin (t+p) → Wide.Base c) (tt : (tips u).card=t)
    (one : Cross.Single r u) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c)
    (mc : ArcBand.copies u r + q = p) (pos : 1≤q) (used : q<p) :
    Harvest.Range r u ↔ b+5*z≤14*t+16*G+3*p+6*q+32 ∨ b+5*z=14*t+16*G+3*p+6*q+34 ∨ b+5*z=14*t+16*G+3*p+6*q+35 := by
  constructor
  · intro rg
    by_contra h
    exact Packing.outHarvest gg bt lo hi zp four budget r rv sz u tt one src mc pos used (by clear * - h;omega) rg
  exact fun h => (Packing.harvest gg bt lo hi zp four budget r rv sz u tt one src mc pos used h).2
#print axioms rangeIff

theorem included {b c t G p q z : ℕ} (gg : 6≤G) (bt : p+z+1≤b) (lo : 3*(G+z)≤t+2) (hi : t≤3*(G+z))
    (zp : 1≤z) (four : t≤4*G) (budget : p+2*z≤t) (r : Fin c) (rv : r.val/2=b) (sz : c+p=r.val+b+t+G)
    (u : Fin (t+p) → Wide.Base c) (tt : (tips u).card=t)
    (one : Cross.Single r u) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c)
    (mc : ArcBand.copies u r + q = p) (pos : 1≤q) (used : q<p)
    (ok : t≤3*p+9+3*q ∨ b+5*z≤14*t+16*G+3*p+6*q+32 ∨ b+5*z=14*t+16*G+3*p+6*q+34 ∨ b+5*z=14*t+16*G+3*p+6*q+35) : Harvest.Scope r u := by
  rcases ok with all|small
  · left;left;left;left;left;right
    refine ⟨r,fun z j e nz => .inl (one z j e nz),?_⟩
    rw [if_pos src]
    unfold ArcBand.budget
    rw [tt]
    dsimp only
    omega
  exact .inr ⟨src,Packing.harvest gg bt lo hi zp four budget r rv sz u tt one src mc pos used small⟩
#print axioms included

end BurrP1.Twin.Spine.Harvest
