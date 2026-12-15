import AYArc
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
/-- Last original position by which a second supply is guaranteed. -/
def endOf (r i : Fin c) (s t h : ℕ) :=
  min (i.val+s+t) (max i.val r.val+2*t)+h

def cost (r i : Fin c) (s t l : ℕ) :=
  r.val+s ≤ i.val+2*(t+l) ∨ (i=r ∧ s≤2*(t+l)+2)

def rescue (r i : Fin c) (u : Fin d → Wide.Base c) (s t h l : ℕ) :=
  cost r i s t l ∨
    (endOf r i s t h<c ∧ ∃ a b : ℕ, i.val<a ∧ a≤b ∧ b≤c ∧ r.val+b≤c+i.val+1 ∧
      endOf r i s t h<a+s ∧ cost r i s t (l+(b-a)) ∧
      ∀ z j, u z=Sum.inl j → j.val+1<c → j.val≤ i.val+s ∨ r.val+b≤j.val+2*t+4+i.val)

/-- The cap and prices are chosen after learning the shift. -/
def Test (r : Fin c) (u : Fin d → Wide.Base c) (t h : ℕ) :=
  ∃ C : ℕ → ℕ, ∀ s, t≤s → s≤t+h → 2*r.val+1≤C s ∧
    ∃ L : Fin d → ℕ, ∀ z i, u z=Sum.inl i →
      L z≤((univ \ tips u).filter fun j => L j<L z).card ∧
      (i.val<r.val → 1≤L z ∧ (C s+1≤2*(r.val+L z) ∨ i.val+s≤r.val+t+2*L z)) ∧
      (r.val≤ i.val ∨ C s<r.val-1+i.val+s → rescue r i u s t h (L z))

variable {R : Fin n} {P : Fin n → V} {g : Fin c → V} {Q : Finset V} {h C : ℕ}
set_option maxHeartbeats 6500000 in
theorem route (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+(c-r.val-1))
    (hr : 4≤r.val) (rv : R.val=r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (lex : Prefix.Optimal A f r g w)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (pos : 1≤t) (ts : t≤s) (sl : s≤t+h) (room : r.val+t+h<c)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (high : ∀ (i : Fin c) (j : Fin n), (r.val≤ i.val ∨ C<f (p i)) → j.val=i.val+s → p i=P j)
    (i : Fin c) (big : r.val≤ i.val ∨ C<f (p i)) (prior : ∀ x∈Q, f x<f (p i))
    (supply : endOf r i s t h<c →
      ∃ Z : Finset (Fin c), Z.card=t ∧ ∀ j∈Z, A (g j) w ∧ i.val+s<j.val ∧ j.val≤endOf r i s t h)
    (cap : 2*r.val+1≤C) (loss : ℕ) (one : i.val<r.val → 1≤loss)
    (paid : rescue r i u s t h loss) (no : ¬Trio.FitsHere A r u) :
    d ≤ (inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card + t + loss := by
  have rk : r.val≤ i.val+s := by have := fr.cap i;omega
  rcases paid with byRank|⟨room',a,b',ia,ab,bc,width,early,byRank,rest⟩
  · have nz : i.val=0 → 1≤loss := fun _ => one (by omega)
    exact band ori full bd fr st hr i loss nz prior c c (by omega) le_rfl le_rfl
      (by intros;omega) (by simpa [cost] using byRank)
  have endLe : i.val+s+t≤endOf r i s t h := by unfold endOf; omega
  have nz : i.val=0 → 1≤loss := fun _ => one (by omega)
  apply band ori full bd fr st hr i loss nz prior a b' ia ab bc _ (by unfold cost at byRank;omega)
  intro j aj jb arc
  obtain ⟨T,tc,send⟩ := supply room'
  clear supply
  have ij : i.val<j.val := by omega
  let x : Fin n := ⟨i.val+s,by omega⟩
  let y : Fin n := ⟨j.val+s,by clear * - room sl len j;omega⟩
  have xv : x.val=i.val+s := rfl
  have yv : y.val=j.val+s := rfl
  have big' : r.val≤j.val ∨ C<f (p j) := by have := fr.mono i j ij;omega
  rw [high j y big' rfl,high i x big rfl] at arc
  apply no
  apply jump ori good full bd b len hr rv fr.wh same lex src tt x y rk (by omega)
    (by omega) (by omega) arc T tc
  · intro j hj;have := send j hj;exact ⟨this.1,this.2.1,by omega⟩
  intro z l e ub
  have := rest z l e ub
  omega

#print axioms route

end BurrP1.Twin.Spine.Rebook
