import BJLong
namespace BurrP1.Twin.Spine.Packing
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


variable {Q : Finset V} {h : ℕ}
/-- A chord at the last requested site can free extra starts. The
earlier requests remain protected for every allowed chord. -/
theorem lastLong (ori : ∀ x y,A x y → ¬ A y x)
    (full : Unified.Full A m f) (bd : c+d=m+2) (b : Frame A f R P w)
    (len : c+(c-r.val-1)+2*t+2≤n)
    (rv : R.val=r.val) (hr : 4≤r.val) (tt : (tips u).card=t)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (high : ∀ (i : Fin c) (j : Fin n),j.val=i.val+s → p i=P j)
    (prior : ∀ i, ∀ x∈Q, f x<f (p i))
    (stop : Blocked A P r u s t h) (ok : PlusLast r u s t h) :
    Trio.FitsHere A r u := by
  by_contra no
  obtain ⟨i,l,δ,prices,ri,pos,sm,span,order,action⟩ := ok
  let x : Fin n := ⟨i.val+s,by omega⟩
  let j : Fin n := ⟨i.val+s+1,by omega⟩
  have xe : x.val=i.val+s := rfl
  have xj : x.val+1=j.val := rfl
  have all := chordsLong ori full bd b len rv hr tt fr st high prior stop order no ri pos sm span x xe
  rcases action with ⟨small,win⟩|⟨limit,wide⟩
  · apply stop i _ x xe win
    exact extremes P x j xj (b.path _ _ xj) (by omega : x.val+1+δ<c) all
  have bill := ceilingGap P x j xj (b.path _ _ xj) (by omega : x.val+1<c)
    (by omega : x.val+1+δ<c+s) all
  omega
#print axioms lastLong

end BurrP1.Twin.Spine.Packing
