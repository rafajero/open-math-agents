import BKGap
namespace BurrP1.Twin.Spine.Prior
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

def Check (b t G p q z M : ℕ) :=
  ∀ s : ℕ, t≤s → s+p+1≤t+b →
    let N := b+t+G-p-1-s
    let W := t+q+2+(s+1)/2
    N+W+2*(t+(p-q))+3+(G+1-z)>s+(p-q-1) ∨
      (M-1)*N < N+W-(p-q)+(M*G-t)

def Band (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∃ b t G p q z M : ℕ, d=t+p ∧ (tips u).card=t ∧ 6≤G ∧ p+z+1≤b ∧ 1≤z ∧ z≤G ∧
    t≤3*(G+z) ∧ p+2*z≤t ∧ 1≤M ∧ t≤M*G ∧ M*G≤t+G ∧
    r.val/2=b ∧ c+p=r.val+b+t+G ∧ Single r u ∧
    (∃ y j,u y=Sum.inl j ∧ j.val+1=c) ∧ ArcBand.copies u r+q=p ∧
    1≤q ∧ q<p ∧ Check b t G p q z M

end BurrP1.Twin.Spine.Prior
