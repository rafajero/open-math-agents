import AXMove
import AXWindow
import AXBalance
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

/-- An unbounded range complementary to Side.Range. -/
def Spread (r : Fin c) (u : Fin d → Wide.Base c) : Prop :=
  ∀ z i, u z=Sum.inl i →
    r.val+((r.val-1)/2-(d-(tips u).card)) ≤ i.val+(tips u).card+2

theorem wide (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d)
    (len : L=t+((r.val-1)/2-(d-t))) (space : r.val+L<c)
    (scope : Spread r u) : Trio.FitsHere A r u := by
  by_contra no
  let m := c+d-2
  let n := c+L
  let R : Fin n := ⟨r.val,by dsimp [n];omega⟩
  have rv : R.val=r.val := rfl
  have size : c+L=n := rfl
  have le : c≤n := by omega
  have bd : c+d=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  obtain ⟨f,good,reach,full⟩ := Unified.fullFork A ori (c:=n+R.val-2) (by omega) (by omega) ch
  obtain ⟨P,v,B,low,bal⟩ := balanced good R (by omega) reach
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
  have hits : c+t≤S.card+L := by
    have a := dense ori good full bd hr src tt few no b opt bal'
    change c≤S.card+_ at a;omega
  obtain ⟨s,lim,j,hj,je,Z,zc,ze⟩ := window S (mem_filter.mpr ⟨mem_univ r,b.br⟩) space hits
  obtain ⟨g,bg,same⟩ := prolong B rv le b fix
  let N := c+s
  have ne : N=c+s := rfl
  let J : Fin N := ⟨r.val,by omega⟩
  have jv : J.val=r.val := rfl
  let emb := Fin.castLE (by omega : N≤n)
  let e := Fin.castLE (by omega : c≤N)
  let G := g ∘ emb
  have small (i : Fin c) : G (e i)=p i := same i
  have fr : Frame A f J G v := by
    refine ⟨bg.wp,by omega,fun i => ?_,fun i => bg.pos _,fun i j u => bg.mono _ _ u,
      fun i => bg.sep _,fun i j u => bg.path _ _ u,?_⟩
    · rw [jv,←rv];exact bg.cap (emb i)
    change A (g (emb J)) v
    rw [show emb J=R by apply Fin.ext;exact rv.symm];exact bg.br
  let idx (i : Fin c) : Fin N := ⟨i.val+s,by omega⟩
  have step (i : Fin c) : (idx i).val=i.val+s := rfl
  have edge : A (G (idx r)) v := by
    rw [show idx r=e j by apply Fin.ext;exact je.symm,small];exact (mem_filter.mp hj).2
  have sz : (Z.image e).card=t := by
    rw [card_image_of_injective _ (show Function.Injective e from fun i j h => Fin.ext (congrArg (fun x : Fin N => x.val) h)),zc]
  apply no
  apply move ori full bd fr ne hr jv (by omega) src tt idx step edge (Z.image e) sz
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    rw [small]
    exact ⟨(ze i hi).2,(mem_filter.mp (ze i hi).1).2⟩
  intro z i e
  have := scope z i e
  rw [tt] at this;omega
#print axioms wide
end BurrP1.Twin.Spine.Side
