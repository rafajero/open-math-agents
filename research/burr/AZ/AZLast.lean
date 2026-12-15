import AZGate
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

variable {h : ℕ} {S : Finset (Fin c)} {g : Fin c → V}
set_option maxHeartbeats 8300000 in
theorem last (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+(c-r.val-1))
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (lex : Prefix.Optimal A f r g w)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (send : ∀ j∈S, A (g j) w) (many : c≤S.card+h) (pos : 1≤t)
    (rg : Window r u t h L) (wide : h≤L+t+5)
    (no : ¬Trio.FitsHere A r u) : ∀ x, ¬ Restart A P S r t h L x := by
  intro v hv
  let U := univ.filter (Restart A P S r t h L)
  obtain ⟨x,hx,mx⟩ := U.exists_max_image Fin.val ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  obtain ⟨rk,sm,y,xy,cap,arc,⟨T,tc,whereT⟩,prior⟩ := (mem_filter.mp hx).2
  have room := rg.1
  apply no
  apply finish ori good full bd b len hr rv low same lex src tt x y rk sm xy (by omega) arc T tc
  · intro j hj; have := whereT j hj; exact ⟨send _ this.1,this.2⟩
  intro z i e _ hi
  apply pay many pos rg (by omega) z i e (by omega) (by intro l; have := prior i hi; omega) (by omega)
  intro x' eq hyp
  have big := mx x' (mem_filter.mpr ⟨mem_univ _,hyp⟩)
  omega

#print axioms last

end BurrP1.Twin.Spine.Retry
