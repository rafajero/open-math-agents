import BCLast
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


def Range (r : Fin c) (u : Fin d → Wide.Base c) :=
  let t := (tips u).card
  let h := (r.val-1)/2-(d-t)
  r.val+(t+h)<c ∧ ∀ s,t≤s → s≤t+h → Direct r u s t h ∨ Last r u s t h

variable {h : ℕ}
set_option maxHeartbeats 10500000 in
theorem occupied (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (rg : Range r u) : Trio.FitsHere A r u := by
  by_cases old : Side.Range r u
  · exact Side.fit ori chi hr old
  unfold Side.Range at old
  have few := Side.tipCount src
  have big : 4≤r.val := by omega
  let t := (tips u).card
  let h := (r.val-1)/2-(d-t)
  have he : h=(r.val-1)/2-(d-t) := rfl
  have hp : 1≤h := by unfold t at he;omega
  by_contra no
  obtain ⟨f,w,P,R,g,p,s,Q,good,full,b,rv,bg,opt,same,fr,_,st,ts,sl,high,prior,j,je,pr⟩ :=
    longPath (fun _ => 0) ori chi big src rfl few (L:=t+h) rfl rg.1 no
  have bd : c+d=c+d-2+2 := by omega
  obtain ⟨bad,total⟩ := Cross.external ori good full bd big src rfl few no bg opt fr.wh h he hp
  have stop : Blocked A P r u s t h := by
    intro i W x xe win supply
    exact restore ori full bd b (by unfold t at *;omega) big rv fr.wh same src rfl good opt no j je pr bad total win x xe supply
  have space : r.val+s<c := by have := rg.1;unfold t at *;omega
  apply no
  rcases rg.2 s ts sl with direct|last
  · exact pure ori full bd big rfl fr st space (by omega)
      (fun i j => high i j (.inr (fr.pos i))) (fun i => prior i (.inr (fr.pos i))) stop direct
  exact lastSite ori full bd b rfl rv big rfl fr st
    (fun i j => high i j (.inr (fr.pos i))) (fun i => prior i (.inr (fr.pos i))) stop last
#print axioms occupied

def Scope (r : Fin c) (u : Fin d → Wide.Base c) :=
  Detour.Scope r u ∨ ((∃ z i,u z=Sum.inl i ∧ i.val+1=c) ∧ Range r u)

theorem combined (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (rg : Scope r u) : Trio.FitsHere A r u := by
  rcases rg with h|⟨src,h⟩
  · exact Detour.combined ori chi hr h
  exact occupied ori chi hr src h
#print axioms combined

end BurrP1.Twin.Spine.Packing
