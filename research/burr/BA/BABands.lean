import BAPath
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


open Retry
variable {h : ℕ}

def Pair (r i : Fin c) (u : Fin d → Wide.Base c) (s t h : ℕ) : Prop :=
  let L := (r.val+s-(i.val+2*t+1))/2
  let x := i.val+s
  let M := max r.val i.val
  x+1<c ∧ 2*(M+h+1)+3*t≤2*c ∧
    ∃ m : ℕ, m≤s ∧ r.val+m≤x+1 ∧ L≤m ∧ 2*L+(c-1-x)≤m+1 ∧
      ∀ z j,u z=Sum.inl j → j.val+1<c → x<j.val → r.val+c+m≤j.val+x+4

def Fans (r : Fin c) (u : Fin d → Wide.Base c) :=
  let t := (tips u).card
  let h := (r.val-1)/2-(d-t)
  ∀ s, t≤s → s≤t+h → ∀ z i,u z=Sum.inl i →
    (r.val≤ i.val ∨ r.val+3≤ i.val+s) →
    r.val+s≤ i.val+2*(t+1) ∨ Pair r i u s t h

omit [Fintype V] [DecidableRel A] in
theorem forcePair (P : Fin n → V) (s0 : s<c)
    (pair0 : Pair r i u s t h)
    (miss : ¬ Retry.Paid A P r i s t) :
    ∃ x y z : Fin n,x.val=i.val+s ∧ c≤y.val ∧ y.val+(c-1-x.val)≤z.val ∧
      r.val+z.val≤c+x.val ∧ A (P y) (P x) ∧ A (P z) (P x) ∧
      ∀ a j,u a=Sum.inl j → j.val+1<c → x.val<j.val → r.val+z.val≤j.val+x.val+3 := by
  obtain ⟨short,_,m,ms,rm,lm,wide,sites⟩ := pair0
  let L := (r.val+s-(i.val+2*t+1))/2
  change L≤m at lm
  change 2*L+_≤m+1 at wide
  have pos : r.val+s≤ i.val+2*(t+1+L) := by unfold L;omega
  have hit (l : ℕ) (lo : c≤l) (hi : l+L≤c+s) :
      ∃ x y : Fin n,x.val=i.val+s ∧ l≤y.val ∧ y.val<l+L ∧ A (P y) (P x) := by
    by_contra bad
    apply miss
    refine ⟨l-s,l+L-s,by omega,by omega,by omega,?_,by omega⟩
    intro x y eq a b e
    exact bad ⟨x,y,eq,by omega,by omega,e⟩
  obtain ⟨x,y,xe,cy,yl,ay⟩ := hit c le_rfl (by omega)
  obtain ⟨x',z,e,zl,zh,az⟩ := hit (c+m-L) (by omega) (by omega)
  rw [show x'=x from Fin.ext (by omega)] at az
  refine ⟨x,y,z,xe,cy,by omega,by omega,ay,az,?_⟩
  intro a j eq nj hj
  have := sites a j eq nj (by omega)
  omega
#print axioms forcePair

end BurrP1.Twin.Spine.Cross
