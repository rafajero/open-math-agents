import AZStart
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

variable {h : ℕ}
set_option maxHeartbeats 10500000 in
theorem main (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d) (pos : 1≤t)
    (he : h=(r.val-1)/2-(d-t)) (size : h≤L+3)
    (rg : Window r u t h L) : Trio.FitsHere A r u := by
  by_contra no
  have room := rg.1
  obtain ⟨f,w,P,R,g,p,s,Q,good,full,b,rv,bg,opt,same,fr,lex,st,ts,sl,high,prior,after⟩ :=
    witness (fun _ => 2*r.val+1) ori chi hr src tt few (L:=t+h) (by omega) (by omega) no
  have bd : c+d=c+d-2+2 := by omega
  let S := univ.filter fun i : Fin c => A (g i) w
  have many : c≤S.card+h := by
    rw [he]
    exact (shortage ori good full bd hr src tt few no bg opt (.inl fr.wh)).2
  have none := Retry.last ori good full bd b rfl hr rv fr.wh same opt src tt
    (S:=S) (fun _ hi => (mem_filter.mp hi).2) many pos rg (by omega) no
  obtain ⟨x,k,ex,kv⟩ := src
  let prices : Fin d → ℕ := fun z => if z=x then 0 else 1
  apply no
  apply Rebook.sorted ori fr st tt prices
  intro z i e
  by_cases zx : z=x
  · subst z
    rw [ex] at e
    have ei := Sum.inl.inj e
    rw [show prices x=0 by simp [prices]]
    exact ⟨top ori full bd fr st hr i (by omega) 0 (.inl (by omega)),by omega⟩
  rw [show prices z=1 by simp [prices,zx]]
  refine ⟨?_,card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,by simp [tips,ex]⟩,
    by simp [prices]⟩⟩⟩
  by_cases big : r.val≤ i.val ∨ 2*r.val+1<f (p i)
  · have cap := fr.cap i
    have paid := beginCost S many pos rg sl z i e (by omega) size (by
      rw [he]
      intro ha
      obtain ⟨Z,zc,ze⟩ := after i ha
      exact ⟨Z,zc,fun j hj => ⟨mem_filter.mpr ⟨mem_univ _,(ze j hj).1⟩,(ze j hj).2⟩⟩) none
    exact useBand ori full bd hr fr st (by omega) high i big (prior i big) paid
  exact bottom ori good full bd fr lex st i (by omega) _ (by omega) (by omega) (.inl (by omega))

#print axioms main

end BurrP1.Twin.Spine.Retry
