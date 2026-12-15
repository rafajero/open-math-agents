import AYRoute
namespace BurrP1.Twin.Spine.Rebook
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach
variable {s : ℕ}
set_option maxHeartbeats 8200000 in
theorem main (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d) (pos : 1≤t)
    {h : ℕ} (he : h=(r.val-1)/2-(d-t)) (room : r.val+t+h<c)
    (test : Test r u t h) : Trio.FitsHere A r u := by
  by_contra no
  obtain ⟨C,ok⟩ := test
  obtain ⟨f,w,P,R,g,p,s,Q,good,full,b,rv,_,opt,same,fr,lex,st,ts,sl,high,prior,after⟩ :=
    witness C ori chi hr src tt few (L:=t+h) (by omega) (by omega) no
  have bd : c+d=c+d-2+2 := by omega
  obtain ⟨cap,L,paid⟩ := ok s ts sl
  apply no
  apply sorted ori fr st tt L
  intro z i e
  obtain ⟨rank,lo,res⟩ := paid z i e
  refine ⟨?_,rank⟩
  by_cases big : r.val≤ i.val ∨ C s<f (p i)
  · have rr := res (by have := fr.cap i;omega)
    have sup : endOf r i s t h<c →
        ∃ Z : Finset (Fin c), Z.card=t ∧ ∀ j∈Z, A (g j) w ∧ i.val+s<j.val ∧ j.val≤endOf r i s t h := by
      rw [he];exact after i
    exact route ori good full bd b rfl hr rv same opt src tt pos ts sl room fr st high
      i big (prior i big) sup cap _ (fun e => (lo e).1) rr no
  have li : i.val<r.val := by omega
  exact bottom ori good full bd fr lex st i li _ (lo li).1 (by omega) (lo li).2

def Scope (r : Fin c) (u : Fin d → Wide.Base c) :=
  Side.Coverage r u ∨
  ((∃ z i, u z=Sum.inl i ∧ i.val+1=c) ∧
    Test r u (tips u).card ((r.val-1)/2-(d-(tips u).card)))

theorem fit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (scope : Scope r u) : Trio.FitsHere A r u := by
  rcases scope with h|⟨src,ok⟩
  · exact Side.combined ori chi hr h
  by_cases rg : Side.Range r u
  · exact Side.fit ori chi hr rg
  by_cases zero : (tips u).card=0
  · exact ArmFree.fit ori chi hr (.inl zero)
  have few := Side.tipCount src
  unfold Side.Range at rg
  exact main ori chi (by omega) src rfl few (by omega) rfl (by omega) ok

#print axioms main
#print axioms fit

end BurrP1.Twin.Spine.Rebook
