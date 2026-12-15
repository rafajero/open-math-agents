import BFPath
/- BE, adaptação de BCFit com a conta de BD para vários destinos. -/
namespace BurrP1.Twin.Spine.WideRank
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
  let h' := r.val/2-(d-t)-1
  r.val+(t+h')<c ∧ ∀ s,t≤s → s≤t+h' → Packing.Direct r u s t h' ∨ Packing.PlusLast r u s t h'

set_option maxHeartbeats 10500000 in
theorem occupied (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (up : DualRank.Upper r u) (rg : Range r u) : Trio.FitsHere A r u := by
  by_cases old : Side.Range r u
  · exact Side.fit ori chi hr old
  unfold Side.Range at old
  have few := Side.tipCount src
  have big : 4≤r.val := by omega
  let t := (tips u).card
  let h' := r.val/2-(d-t)-1
  by_contra no
  obtain ⟨f,w,P,R,g,p,s,Q,full,b,rv,_,bad,total,same,fr,st,ts,sl,high,prior,j,je,pr⟩ :=
    BridgeRank.plusPath ori chi up big src rfl few (L:=t+h') rfl rg.1 no
  have bd : c+d=c+d-2+2 := by omega
  have stop : Packing.Blocked A P r u s t h' := by
    intro i W x xe win supply
    exact BridgeRank.restore ori full bd b (by omega) big rv fr.wh same src rfl up no j je pr bad total win x xe supply
  have space : r.val+s<c := by have := rg.1;unfold t at *;omega
  apply no
  rcases rg.2 s ts sl with direct|last
  · exact Packing.pure ori full bd big rfl fr st space (by omega) high prior stop direct
  exact Packing.lastPlus ori full bd b rfl rv big rfl fr st high prior stop last
#print axioms occupied

def Scope (r : Fin c) (u : Fin d → Wide.Base c) :=
  ArcBand.Extra r u ∨ ((∃ z i,u z=Sum.inl i ∧ i.val+1=c) ∧ DualRank.Upper r u ∧ Range r u)

theorem combined (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (rg : Scope r u) : Trio.FitsHere A r u := by
  rcases rg with h|⟨src,up,h⟩
  · exact ArcBand.bigFit ori chi hr h
  exact occupied ori chi hr src up h
#print axioms combined

end BurrP1.Twin.Spine.WideRank
