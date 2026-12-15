import BLGap
/- BE, adaptação de BCRecover com o ganho de paridade de BDLocate. -/
namespace BurrP1.Twin.Spine.BridgeRank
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

variable {g : Fin c → V}
set_option maxHeartbeats 8700000 in
theorem restoreWith {H W : ℕ} (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : c+(c-r.val-1)≤n)
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (up : DualRank.Upper r u)
    (no : ¬Trio.FitsHere A r u)
    (j : Fin c) (je : j.val=r.val+s)
    (prior : (univ.filter fun l => A (g l) w ∧ l.val<j.val).card=r.val+t)
    (bad : (inc A univ w \ insert w (univ.image g)).card < t)
    (total : c+d+H ≤ (univ.filter fun i => A (g i) w).card+r.val/2+
       (inc A univ w \ insert w (univ.image g)).card)

    (hc : d-t+1+H≤r.val/2)
    (win : Packing.Window r i u s t (r.val/2-(d-t)-1-H) W)
    (x : Fin n) (xe : x.val=i.val+s)
    (supply : ∀ L≤s, ∃ Y : Finset (Fin n),
      (∀ y∈Y, c≤y.val ∧ y.val<c+L ∧ A (P y) (P x)) ∧ W≤Y.card+(s-L)) : False := by
  obtain ⟨rk,sm,over|⟨L,ls,cap,ok,sites⟩⟩ := win
  · obtain ⟨Y,arc,sz⟩ := supply s le_rfl
    have := Ascent.width Y c (c+s) (fun j hj => ⟨(arc j hj).1,(arc j hj).2.1⟩)
    omega
  obtain ⟨Y,arcs,card⟩ := supply L ls
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  let M : Fin c := ⟨max r.val i.val,by omega⟩
  have mv : M.val=max r.val i.val := rfl
  let h := r.val/2-(d-t)-1-H
  have few := Side.tipCount src
  have ub := (Cross.reserves g j h (i:=M) (by omega) je prior (by unfold h;omega)).2
  have right : c ≤ M.val+h+2+(univ.filter fun l => i.val+s<l.val ∧ A (g l) w).card+
      (inc A univ w \ insert w (univ.image g)).card := by
    refine ub.trans (Nat.add_le_add_right (Nat.add_le_add_left (card_le_card ?_) _) _)
    intro v hv
    obtain ⟨a,l,e⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨a,by omega,e⟩
  have recov := DualRank.recover ori full bd b len hr rv low same src tt up x (by omega) (by omega) no

  let E := inc A univ w \ used w g
  have ready := ok.mono (Y:=Y.card) (by omega)
  apply (not_le_of_gt bad)
  apply Packing.overlap P pi _ _ _ E Y ready
  intro y hy
  obtain ⟨cy,yl,arc⟩ := arcs y hy
  obtain ⟨B,eb,bp⟩ := recov y cy (by omega) arc (by
    intro v l a ne ll
    have := sites v l a ne (by omega)
    omega)
  refine ⟨B,?_,?_⟩
  · have eq := card_sdiff_add_card_inter E B
    rw [←xe] at right
    unfold E at eq ⊢
    unfold used at eb eq ⊢
    omega
  rwa [←xe]
#print axioms restoreWith

end BurrP1.Twin.Spine.BridgeRank
