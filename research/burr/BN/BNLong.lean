import BNDual
import BNFirst
import BNStart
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
theorem freeRestart (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d) (pos : 1≤t)
    (he : h=(r.val-1)/2-(d-t)) (room : r.val+1+2*h+2*t ≤ c) :
    Trio.FitsHere A r u := by
  by_contra no
  obtain ⟨f,w,P,R,g,s,j,good,full,b,rv,bg,opt,same,ts,sl,je,send,prior,low⟩ :=
    Cross.locate ori chi hr src tt few (L:=t+h) (by omega) (by omega) no
  have bd : c+d=c+d-2+2 := by omega
  let S := univ.filter fun i : Fin c => A (g i) w
  have many : c≤S.card+h := by
    rw [he]
    exact (shortage ori good full bd hr src tt few no bg opt (.inl low)).2
  have pr : (S.filter fun l => l.val<j.val).card=r.val+t := by
    simpa only [S,filter_filter] using prior
  obtain ⟨paid,extra⟩ := newBands ori good full bd b rfl hr rv low same opt src tt
    (S:=S) (fun _ hi => (mem_filter.mp hi).2) many pos room no ts sl j je
    (mem_filter.mpr ⟨mem_univ _,send⟩) pr
  have len : c+s≤c+(c-r.val-1) := by omega
  obtain ⟨p,fr,lex,high,first⟩ := firstBand b rv hr len low
    (fun x hx => by rw [same x j (by omega)];exact send)
  have ref (i : Fin c) (hi : r.val ≤ i.val) (y : Fin (c+(c-r.val-1))) (ey : y.val=i.val+s) :
      p i=P y := high i y hi ey
  have atR : p r=g j := by
    let x : Fin (c+(c-r.val-1)) := ⟨r.val+s,by omega⟩
    exact (ref r le_rfl x rfl).trans (same x j je.symm)
  obtain ⟨Q,st,stock⟩ := Rebook.reserve fr bg.base.inj r le_rfl
    (S.filter fun l => l.val<j.val) pr.ge (by
      intro l hl
      obtain ⟨hl,v⟩ := mem_filter.mp hl
      rw [atR]
      exact ⟨(mem_filter.mp hl).2,bg.pos _,bg.mono _ _ v⟩)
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
  by_cases big : r.val ≤ i.val
  · obtain ⟨l,end',il,le,ec,miss,cost⟩ := paid i big
    have under (v) (hv : v∈Q) : f v<f (p i) := by
      have t := stock v hv
      rcases big.eq_or_lt with eq|lt
      · rw [← Fin.ext eq];exact t
      exact t.trans (fr.mono _ _ lt)
    apply band ori full bd fr st hr i 1 (by omega) under l end' il le ec _ (.inl cost)
    intro k lo hi
    let u : Fin (c+(c-r.val-1)) := ⟨i.val+s,by omega⟩
    let v : Fin (c+(c-r.val-1)) := ⟨k.val+s,by omega⟩
    rw [ref _ big _ (rfl : u.val=i.val+s),ref k (by omega) v rfl]
    exact miss u v rfl (by dsimp [v];omega) (by dsimp [v];omega)
  by_cases cheap : f (p i)≤2*r.val+1
  · exact bottom ori good full bd fr lex st i (by omega) _ (by omega) cheap (.inl (by omega))
  obtain ⟨⟨y,yl,yh,eq⟩,block⟩ := first i (by omega) (by omega)
  obtain ⟨l,end',rl,le,ec,forbid,ban⟩ := extra y yl yh
  apply lowerBand ori full bd fr st i l end' (by omega) rl le ec block
  · intro k lo hi
    let v : Fin (c+(c-r.val-1)) := ⟨k.val+s,by omega⟩
    rw [ref k (by omega) v rfl,eq]
    exact ban v (by dsimp [v];omega) (by dsimp [v];omega)
  rw [eq]
  have := b.cap y
  omega
#print axioms freeRestart
end BurrP1.Twin.Spine.Retry
