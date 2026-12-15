import BARefund
namespace BurrP1.Twin.Spine.Cross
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

variable {h : ℕ}
set_option maxHeartbeats 10500000 in
theorem fans (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d)
    (he : h=(r.val-1)/2-(d-t)) (hp : 1≤h)
    (rg : Fans r u) : Trio.FitsHere A r u := by
  by_contra no
  by_cases old : Side.Range r u
  · exact False.elim (no (Side.fit ori chi (by omega) old))
  unfold Side.Range at old
  obtain ⟨f,w,P,R,g,p,s,Q,good,full,b,rv,bg,opt,same,fr,lex,st,ts,sl,high,prior,j,je,pr⟩ :=
    refinePath (fun _ => 2*r.val+1) ori chi hr src tt few (L:=t+h) (by omega) (by omega) no
  have bd : c+d=c+d-2+2 := by omega
  obtain ⟨bad,total⟩ := external ori good full bd hr src tt few no bg opt fr.wh h he hp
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
    have paid : Retry.Paid A P r i s (tips u).card := by
      rcases rg s (by omega) (by omega) z i e (by omega) with free|pair0
      · exact ⟨c,c,i.isLt,le_rfl,le_rfl,by intros;omega,by omega⟩
      rw [tt] at pair0 ⊢
      rw [← he] at pair0
      exact refund ori full bd b rfl hr rv fr.wh same ⟨x,k,ex,kv⟩ tt good opt no j je pr bad total pair0 (by omega)
    rw [tt] at paid
    exact Retry.useBand ori full bd hr fr st (by omega) high i big (prior i big) paid
  exact bottom ori good full bd fr lex st i (by omega) _ (by omega) (by omega) (.inl (by omega))

#print axioms fans


theorem groupFit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (rg : Fans r u) : Trio.FitsHere A r u := by
  by_cases old : Side.Range r u
  · exact Side.fit ori chi hr old
  unfold Side.Range at old
  exact fans ori chi (by omega) src rfl (Side.tipCount src) rfl (by omega) rg
#print axioms groupFit

theorem several (r : Fin c) (u : Fin d → Wide.Base c)
    (pos : 2≤(tips u).card) (arm : c-r.val-1≤4*(tips u).card+4)
    (sites : ∀ z i,u z=Sum.inl i → i.val+1<c →
      r.val≤ i.val ∧ i.val≤r.val+2*(tips u).card+3 ∧
      2*(i.val+((r.val-1)/2-(d-(tips u).card))+1)+3*(tips u).card≤2*c)
    (space : r.val+(tips u).card+((r.val-1)/2-(d-(tips u).card))<c) :
    Fans r u := by
  intro s ts sl z i e _
  by_cases free : r.val+s≤ i.val+2*((tips u).card+1)
  · exact .inl free
  obtain ⟨l,u',a⟩ := sites z i e (by omega)
  right
  unfold Pair
  dsimp only
  refine ⟨by omega,by omega,s,le_rfl,by omega,by omega,by omega,?_⟩
  intro v j h ne jx
  have := (sites v j h ne).2.1
  omega
#print axioms several

end BurrP1.Twin.Spine.Cross
