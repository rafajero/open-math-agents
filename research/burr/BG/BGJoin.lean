import BGExclude
namespace BurrP1.Twin.Spine.Late
open Finset Wide Tier
open scoped Classical
theorem sixIff {b c t G : ℕ} (gg : 6≤G) (bt : 3≤b) (lo : 3*G+1≤t) (hi : t≤3*G+6)
    (r : Fin c)
    (rv : r.val=2*b+1) (sz : c+2=r.val+b+t+G)
    (u : Fin (t+2) → Wide.Base c) (tt : (tips u).card=t)
    (z : Fin (t+2)) (ez : u z=Sum.inl r) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c) :
    Late.Range r u ↔ b≤14*t+16*G+24 ∨ b=14*t+16*G+26 ∨ b=14*t+16*G+27 := by
  constructor
  · intro ok
    by_contra no
    exact Packing.lateExcluded gg lo hi (by omega) r rv sz u tt z ez ok
  intro small
  exact (Packing.lateSix gg bt lo hi small r rv sz u tt z ez src).2
#print axioms sixIff

theorem sixCovered {b c t G : ℕ} (gg : 6≤G) (bt : 3≤b) (lo : 3*G+1≤t) (hi : t≤3*G+6)
    (r : Fin c)
    (rv : r.val=2*b+1) (sz : c+2=r.val+b+t+G)
    (u : Fin (t+2) → Wide.Base c) (tt : (tips u).card=t)
    (z : Fin (t+2)) (ez : u z=Sum.inl r) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c)
    (small : b≤14*t+16*G+24 ∨ b=14*t+16*G+26 ∨ b=14*t+16*G+27) : Late.Scope r u :=
  .inr ⟨src,Packing.lateSix gg bt lo hi small r rv sz u tt z ez src⟩
#print axioms sixCovered

end BurrP1.Twin.Spine.Late
