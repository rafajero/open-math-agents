import DriftRange
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

variable {k : ℕ}
def Shape (T : Digraph (Fin k)) :=
  ∃ c a l t : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ (Fin l ⊕ Fin t)), ∃ r : Fin c,
    c=r.val+1+a ∧ (r.val=1 ∨ (2 ≤ r.val ∧ Range r.val a l t)) ∧
    ∀ x y, T.Adj x y → (Relay.target r l t).Adj (e x) (e y)

theorem first (D : Digraph V) (r : Fin c) (eq : r.val=1) (l t : ℕ)
    (chi : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l t) := by
  let k := c+1+(l+t)
  let e : Fin k ≃ (Wide.Base c ⊕ (Fin l ⊕ Fin t)) :=
    (Fintype.equivFinOfCardEq (by simp [Wide.Base,k])).symm
  let T : Digraph (Fin k) := ⟨fun x y => (Relay.target r l t).Adj (e x) (e y)⟩
  let σ : (Fin l ⊕ Fin t) ≃ Fin (l+t) := Fintype.equivFinOfCardEq (by simp)
  let b := Equiv.sumCongr (Equiv.refl (Wide.Base c)) σ
  let u := fun z => Sum.elim (fun _ : Fin l => (Sum.inl r : Wide.Base c))
    (fun _ : Fin t => Sum.inr ()) (σ.symm z)
  have move : ∀ x y, (Relay.target r l t).Adj x y → Fork.Edge u (b x) (b y) := by
    rintro ((i|i)|(i|i)) ((v|v)|(v|v)) h <;>
      simp only [Relay.target,Wide.Link] at h <;>
      simp [b,Fork.Edge,Fork.Link,u,h,eq]
  have shape : Fork.Shape T := ⟨c,l+t,e.trans b,u,by omega,fun x y h => move _ _ h⟩
  obtain ⟨p,pi,pe⟩ := Fork.embed D (by omega) chi T shape
  refine ⟨p ∘ e.symm,pi.comp e.symm.injective,fun x y h => pe _ _ ?_⟩
  simpa [T] using h
#print axioms first

theorem pair (D : Digraph V) (r : Fin c) (len : c=r.val+1+a)
    (fit : r.val=1 ∨ (2 ≤ r.val ∧ Range r.val a l t))
    (chi : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l t) := by
  rcases fit with eq|⟨pos,range⟩
  · exact first D r eq l t chi
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+(l+t)-2
  let n := r.val+1+2*a+2*(l+t)
  have budget : c+(l+t)=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2=2*(c+1+(l+t))-2 by omega];exact chi
  obtain ⟨s,f,ok,reach⟩ := longFork E.Adj ori (c:=n+r.val-1)
    (by unfold n;omega) (by unfold n;omega) ch
  exact atStage D E.Adj ori sub r pos len range (n:=n) rfl budget f ok reach
#print axioms pair

theorem unrestricted (D : Digraph V) (r : Fin c) (pos : 0 < r.val) (len : c=r.val+1+a)
    (extra : 3*r.val ≤ a+3)
    (chi : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l t) := by
  apply pair D r len _ chi
  by_cases b : r.val=1
  · exact .inl b
  exact .inr ⟨by omega,uniform (by omega) extra⟩
#print axioms unrestricted

end BurrP1.Twin.Spine.Drift
