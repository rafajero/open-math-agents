import BMPack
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

/-- Com leques de seis posições excluídos, o limite global de posições
    e o custo dos três primeiros intervalos não podem saturar juntos. -/
theorem sixRoom {s N Y : ℕ} (all : Y+s/6≤s)
    (many : N+(s+1)/2+2≤Y) : (4-1)*(N-N/6)<Y := by
  omega

#print axioms sixRoom

/-- Recuperação em quatro intervalos após contar as posições vazias
    no bloco todo e em cada intervalo. Adapta restoreWith e deficit. -/
theorem restoreHoles {B G s : ℕ} {g : Fin c → V} 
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
    (hc : d-t+1≤B) (mt : t≤4*G) (ban : NoFan A 6)
    (Y : Finset (Fin n))
    (arcs : ∀ y∈Y, c≤y.val ∧ y.val<c+s ∧ A (P y) (P x))
    (card : (c-1-x.val)+(s+1)/2+2≤Y.card) : False := by
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  have all := holes P pi b.path (P x) (by omega : c+s≤n) ban Y arcs
  have ready := sixRoom all card
  have few := Side.tipCount src
  let h := B-(d-t)-1
  have right := (Cross.reserves (r:=r) (i:=r) g j h le_rfl je prior (by unfold h;omega)).2
  rw [←xe] at right
  have recov := DualRank.recover ori full bd b len hr rv low same src tt up x (by omega) sm no
  let E := inc A univ w \ used w g
  apply (not_le_of_gt bad)
  refine mt.trans (packedHoles P pi b.path (P x) ban (c-1-x.val) G 4 E Y ?_ ready ?_)
  · intro y hy
    obtain ⟨_,yl,arc⟩ := arcs y hy
    exact ⟨by omega,arc⟩
  intro y hy
  obtain ⟨cy,yl,arc⟩ := arcs y hy
  obtain ⟨U,eb,bp⟩ := recov y cy (by omega) arc (by
    intro v l a ne ll
    have := one v l a ne
    omega)
  refine ⟨U,?_,bp⟩
  have count := card_sdiff_add_card_inter E U
  unfold E at count ⊢
  unfold used at eb count ⊢
  unfold h at right
  omega

#print axioms restoreHoles
end BurrP1.Twin.Spine.Rigid
