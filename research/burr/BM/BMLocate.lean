import BLGroup
namespace BurrP1.Twin.Spine.DualRank
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

theorem ranked (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (le : c≤n) (room : n+r.val≤2*(c+d)) (up : Upper r u) (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d)
    (len : L=t+((r.val-1)/2-(d-t))) (space : r.val+L<c)
    (no : ¬Trio.FitsHere A r u) :
    ∃ (f : V → ℕ) (w : V) (P : Fin n → V) (R : Fin n)
      (g : Fin c → V) (s : ℕ) (j : Fin c),
     PairStage.Good A f ∧ PairStage.Full A (c+d-2) f ∧
     Frame A f R P w ∧ R.val=r.val ∧ Frame A f r g w ∧ (inc A univ w \ insert w (univ.image g)).card < t ∧
     c+d ≤ (univ.filter (fun i => A (g i) w)).card+r.val/2+
       (inc A univ w \ insert w (univ.image g)).card ∧
     (∀ (i : Fin n) (v : Fin c), i.val=v.val → P i=g v) ∧
     t≤s ∧ s≤L ∧ j.val=r.val+s ∧ A (g j) w ∧
     (univ.filter fun i => A (g i) w ∧ i.val<j.val).card=r.val+t ∧ f w<r.val := by
  let m := c+d-2
  let R : Fin n := ⟨r.val,by omega⟩
  have rv : R.val=r.val := rfl
  have bd : c+d=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  obtain ⟨f,good,reach,rich⟩ := PairStage.fullFork A ori (c:=n+R.val-2) (by omega) (by omega) ch
  obtain ⟨P,v,B,low,bal⟩ := PairStage.balanced good R (by omega) reach
  let h := Fin.castLE le
  have hr' : h r=R := by apply Fin.ext;exact rv.symm
  let Q := P ∘ h
  have frame : Frame A f r Q v := by
    refine ⟨B.wp,by omega,fun i => ?_,fun i => B.pos _,fun i j u => B.mono _ _ u,
      fun i => B.sep _,fun i j u => B.path _ _ u,?_⟩
    · rw [←rv];exact B.cap (h i)
    change A (P (h r)) v
    rw [hr'];exact B.br
  have bal' : f v<r.val ∨ ∀ j : Fin c, j.val<r.val → f (Q j)≤f v := by
    rcases bal with e|e
    · exact .inl e
    exact .inr (fun j hj => e (h j) hj)
  let S := univ.filter (fun j => A (Q j) v)
  have full := PairStage.original A rich
  obtain ⟨bad,lowW,hits⟩ := DualRank.shortage ori up full bd hr src tt few no frame bal'
  change c≤S.card+_ at hits
  have total := stock ori bd frame lowW (fun x hx => by
    obtain ⟨q,lt,hit⟩ := rich x hx
    exact ⟨q,lt,hit.2⟩)
  obtain ⟨s,st,sl,j,hj,je,prior,_⟩ := Rebook.choose (r:=r) (t:=t) S (by omega)
  refine ⟨f,v,P,R,Q,s,j,good,rich,B,rv,frame,bad,total,?_,st,by omega,je,
    (mem_filter.mp hj).2,?_,lowW⟩
  · intro i l e
    rw [show i=h l from Fin.ext e]
    rfl
  simpa only [S,filter_filter] using prior
#print axioms ranked
end BurrP1.Twin.Spine.DualRank
