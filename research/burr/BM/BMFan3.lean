import BMFan4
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

/-- A ausência de leques em 3 posições permite usar sete intervalos. -/
theorem restoreHoles3 {B G s : ℕ} {g : Fin c → V} 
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
    (total : c+d ≤ (univ.filter fun i => A (g i) w).card+r.val/2+
       (inc A univ w \ insert w (univ.image g)).card)

    (x : Fin n) (xe : x.val=r.val+s) (sm : x.val+1<c)
    (eq : r.val/2=B) (sz : c+(d-t)=r.val+B+t+G)
    (hc : d-t+1≤B) (mt : t≤7*G) (ban : NoFan A 3)
    (Y : Finset (Fin n))
    (arcs : ∀ y∈Y, c≤y.val ∧ y.val<c+s ∧ A (P y) (P x))
    (card : (c-1-x.val)+(s+1)/2+2≤Y.card) : False := by
  apply restoreHolesMany (M:=7) ori full bd b len hr rv low same src tt up one no j je prior
    bad total x xe sm eq sz hc mt ban _ Y arcs card
  intro N w bloc many
  omega

#print axioms restoreHoles3
end BurrP1.Twin.Spine.Rigid
