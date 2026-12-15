import AZCount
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

variable {h : ℕ} {S : Finset (Fin c)}

/-- A chord y → x on the original path which permits a fresh start.
The prefix bound accounts only for actual senders through the next target. -/
def Restart (A : V → V → Prop) (P : Fin n → V) (S : Finset (Fin c))
    (r : Fin c) (t h L : ℕ) (x : Fin n) :=
  r.val≤x.val ∧ x.val+1<c ∧ ∃ y : Fin n,
    x.val<y.val ∧ y.val≤x.val+1+t+h+L ∧ A (P y) (P x) ∧
    (∃ T : Finset (Fin c), T.card=t ∧ ∀ j∈T, j∈S ∧ x.val<j.val ∧ j.val<y.val) ∧
    ∀ i : Fin c, x.val< i.val → upto S (i.val+(y.val-x.val-1)) ≤ i.val+1+t+L

def Window (r : Fin c) (u : Fin d → Wide.Base c) (t h L : ℕ) :=
  r.val+2*t+h+L<c ∧
  ∀ z i, u z=Sum.inl i → r.val+h+L≤ i.val+t+2 ∨ i.val+2*t+h+L<c

omit [Fintype V] [DecidableRel A] in
/-- Either the raw cost is met, or absence of a later restart pays
the deficit by forbidding an interval of L+1 senders. -/
theorem pay (many : c≤S.card+h) (pos : 1≤t)
    (rg : Window r u t h L) (sl : s≤t+h+L)
    (z : Fin d) (i : Fin c) (req : u z=Sum.inl i)
    (rk : r.val≤ i.val+s)
    (left : i.val+2*t+h+L<c → upto S (i.val+s) + t ≤ S.card)
    (need : r.val+s ≤ i.val+2*(t+L+2))
    (none : ∀ x : Fin n, x.val=i.val+s → ¬Restart A P S r t h L x) :
    Paid A P r i s t := by
  by_cases easy : r.val+s ≤ i.val+2*(t+1)
  · exact ⟨c,c,i.isLt,le_rfl,le_rfl,by intros;omega,by omega⟩
  have length := (rg.2 z i req).resolve_left (by omega)
  obtain ⟨M,km,mc,ub,stk,tail⟩ := stop S many (i.val+s) pos (left length)
  let l := M+1-s
  have lv : l+s=M+1 := by dsimp [l];omega
  refine ⟨l,l+L+1,by omega,by omega,by omega,?_,by omega⟩
  intro x y ex early late arc
  apply none x ex
  refine ⟨by omega,by omega,y,by omega,by omega,arc,?_,?_⟩
  · obtain ⟨T,tc,hm⟩ := stk
    refine ⟨T,tc,?_⟩
    intro a ha
    have := hm a ha
    exact ⟨this.1,by omega,by omega⟩
  intro j jl
  have := tail (j.val+(y.val-x.val-1)) (by omega)
  omega

#print axioms pay

end BurrP1.Twin.Spine.Retry
