import BCStarts
/- Adapted from BALocate.lean for the extended path. -/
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

theorem longLocate (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d)
    (len : L=t+((r.val-1)/2-(d-t))) (space : r.val+L<c)
    (no : ¬Trio.FitsHere A r u) :
    ∃ (f : V → ℕ) (w : V) (P : Fin (c+(c-r.val-1)+2*t) → V) (R : Fin (c+(c-r.val-1)+2*t))
      (g : Fin c → V) (s : ℕ) (j : Fin c),
     Wide.Good A f ∧ Unified.Full A (c+d-2) f ∧
     Frame A f R P w ∧ R.val=r.val ∧ Frame A f r g w ∧ Prefix.Optimal A f r g w ∧
     (∀ (i : Fin (c+(c-r.val-1)+2*t)) (v : Fin c), i.val=v.val → P i=g v) ∧
     t≤s ∧ s≤L ∧ j.val=r.val+s ∧ A (g j) w ∧
     (univ.filter fun i => A (g i) w ∧ i.val<j.val).card=r.val+t ∧ f w<r.val := by
  let m := c+d-2
  let n := c+(c-r.val-1)+2*t
  let R : Fin n := ⟨r.val,by dsimp [n];omega⟩
  have rv : R.val=r.val := rfl
  have size : c+(c-r.val-1)+2*t=n := rfl
  have le : c≤n := by omega
  have bd : c+d=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  obtain ⟨f,good,reach,full⟩ := Unified.fullFork A ori (c:=n+R.val-2) (by omega) (by omega) ch
  obtain ⟨P,v,B,low,bal⟩ := Side.balanced good R (by omega) reach
  let h := Fin.castLE le
  have hr' : h r=R := by apply Fin.ext;exact rv.symm
  let Q := P ∘ h
  have frame : Frame A f r Q v := by
    refine ⟨B.wp,by omega,fun i => ?_,fun i => B.pos _,fun i j u => B.mono _ _ u,
      fun i => B.sep _,fun i j u => B.path _ _ u,?_⟩
    · rw [←rv];exact B.cap (h i)
    change A (P (h r)) v
    rw [hr'];exact B.br
  obtain ⟨p,b,fix,opt⟩ := Prefix.improve v Q frame r.val le_rfl
  have bal' : f v<r.val ∨ ∀ j : Fin c, j.val<r.val → f (p j)≤f v := by
    rcases bal with e|e
    · left;omega
    right
    let y : Fin c := ⟨r.val-1,by omega⟩
    have sy : y.val+1=r.val := by dsimp [y];omega
    have cap := opt y (by omega) Q frame (fun i hi => (fix i (by omega)).symm)
    have hv : (h y).val=y.val := rfl
    have hyp : f (Q y)≤f v := e (h y) (by omega)
    intro i hi
    by_cases eq : i=y
    · rw [eq];omega
    exact (b.mono i y (by omega)).le.trans (cap.trans hyp)
  let S := univ.filter (fun j => A (p j) v)
  obtain ⟨lowW,hits⟩ := shortage ori good full bd hr src tt few no b opt bal'
  change c≤S.card+_ at hits
  obtain ⟨s,st,sl,j,hj,je,prior,_⟩ := Rebook.choose (r:=r) (t:=t) S (by omega)
  obtain ⟨g,bg,same⟩ := Side.prolong B rv le b fix

  refine ⟨f,v,g,R,p,s,j,good,full,bg,rv,b,opt,?_,st,by omega,je,
    (mem_filter.mp hj).2,?_,lowW⟩
  · intro i l e
    rw [show i=h l from Fin.ext e]
    exact same l
  simpa only [S,filter_filter] using prior
#print axioms longLocate

end BurrP1.Twin.Spine.Packing
