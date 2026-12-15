import AZPass
namespace BurrP1.Twin.Spine.Retry
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5500000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}
variable {g : Fin c → V}
theorem finish (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+(c-r.val-1))
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (lex : Prefix.Optimal A f r g w)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (x y : Fin n) (rk : r.val≤x.val) (small : x.val+1<c)
    (lt : x.val<y.val) (width : r.val+y.val<c+x.val+1)
    (arc : A (P y) (P x))
    (T : Finset (Fin c)) (tc : T.card=t)
    (send : ∀ j∈T, A (g j) w ∧ x.val<j.val ∧ j.val<y.val)
    (rest : ∀ z i, u z=Sum.inl i → i.val+1<c →
      x.val< i.val → Paid A P r i (y.val-x.val-1) t) :
    Trio.FitsHere A r u := by
  let b' := y.val-x.val-1
  have yk : y.val=x.val+1+b' := by dsimp [b'];omega
  let M := c+b'
  have me : M=c+b' := rfl
  let k : Fin M := ⟨r.val,by omega⟩
  have kr : k.val=r.val := rfl
  let fwd := Fin.castLE (by omega : c≤M)
  let back := Fin.castLE (by omega : M≤n)
  let H := P ∘ back
  have fr' : Frame A f k H w := Side.trim b (by omega) (by omega) (by omega)
  have ts : (T.image fwd).card=t := by
    rw [card_image_of_injective _ (show Function.Injective fwd from
      fun i j h => Fin.ext (congrArg (fun x : Fin M => x.val) h)),tc]
  have same' (i : Fin M) (j : Fin c) (e : i.val=j.val) : H i=g j := same _ _ e
  have opt := Rebook.lift fr' kr low (by omega) same' lex
  apply passGap ori good full bd fr' me hr kr (by omega) opt src tt x.val rk small (by omega)
    _ (T.image fwd) ts
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    obtain ⟨aS,al,ah⟩ := send a ha
    have fw : (fwd a).val=a.val := rfl
    rw [same' _ a rfl];exact ⟨by omega,by omega,aS⟩
  · intro z i e h v
    obtain ⟨l,u,il,lu,uc,miss,cost⟩ := rest z i e h v
    exact ⟨l,u,il,lu,uc,fun a b => miss (back a) (back b),cost⟩
  intro a v l h
  have ax : H a=P x := congrArg P (show back a=x from Fin.ext l)
  have vx : H v=P y := congrArg P (show back v=y from Fin.ext (h.trans yk.symm))
  rw [vx,ax];exact arc

#print axioms finish

end BurrP1.Twin.Spine.Retry
