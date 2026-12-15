import BFGap
namespace BurrP1.Twin.Spine.WideRank
open Finset Wide Tier
open scoped Classical
theorem sixIff {b c t : ℕ} (bt : 3≤b) (lo : 19≤t) (hi : t≤24)
    (r : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+t+4)
    (u : Fin (t+2) → Wide.Base c) (tt : (tips u).card=t)
    (z : Fin (t+2)) (ez : u z=Sum.inl r) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c) :
    WideRank.Range r u ↔ b≤14*t+95 ∨ b=14*t+97 ∨ b=14*t+98 := by
  constructor
  · intro ok
    by_contra no
    exact Packing.plusGap lo hi (by omega) r rv sz u tt z ez ok
  intro small
  exact (Packing.plusSix bt lo hi small r rv sz u tt z ez src).2
#print axioms sixIff

theorem sixCovered {b c t : ℕ} (bt : 3≤b) (lo : 19≤t) (hi : t≤24)
    (r : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+t+4)
    (u : Fin (t+2) → Wide.Base c) (tt : (tips u).card=t)
    (z : Fin (t+2)) (ez : u z=Sum.inl r) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c)
    (small : b≤14*t+95 ∨ b=14*t+97 ∨ b=14*t+98) : WideRank.Scope r u :=
  .inr ⟨src,Packing.plusSix bt lo hi small r rv sz u tt z ez src⟩
#print axioms sixCovered

end BurrP1.Twin.Spine.WideRank
