import CrookLoads
import LowerSeries
import RichSeries

/- CrookFinal -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}

def Case (r a l t : ℕ) :=
  2*r ≤ a+2 ∨ (2≤r ∧
    ((1≤l ∧ t=1 ∧ Bounds r a l) ∨
     (l=0 ∧ (2 * max 2 ((r+1)/2) ≤ a+2 ∨ max 2 ((r+1)/2)+t ≤ a+1))))

def Shape (T : Digraph (Fin k)) :=
  ∃ c a l t : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ (Fin l ⊕ Fin t)), ∃ r : Fin c,
    c=r.val+1+a ∧ 0<r.val ∧ Case r.val a l t ∧
    ∀ x y, T.Adj x y → (Relay.target r l t).Adj (e x) (e y)

theorem combine (D : Digraph V) {c l a t : ℕ} (r : Fin c)
    (pos : 0<r.val) (len : c=r.val+1+a) (fit : Case r.val a l t)
    (chi : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l t) := by
  rcases fit with arm|⟨two,⟨pl,rfl,u⟩|⟨rfl,u⟩⟩
  · exact uniform D r pos len arm chi
  · exact pair D r two len pl u chi
  exact tipRange D r two len u chi
#print axioms combine

theorem embedPair (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape T) : ContainsSubdigraph D T := by
  obtain ⟨c,a,l,t,e,r,len,pos,fit,arcs⟩ := shape
  have sz : k=c+1+(l+t) := by simpa [Wide.Base] using Fintype.card_congr e
  have high : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber := by
    rwa [← sz]
  obtain ⟨g,gi,ge⟩ := combine D r pos len fit high
  exact ⟨g ∘ e,gi.comp e.injective,fun _ _ h => ge _ _ (arcs _ _ h)⟩
#print axioms embedPair

def Covered (T : Digraph (Fin k)) := Shape T ∨ Lower.Mixed T

theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Covered T) : ContainsSubdigraph D T :=
  shape.elim (embedPair D chi T) (Lower.embedMixed D hk chi T)
#print axioms embed

theorem embedDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Covered (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embed (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms embedDual

theorem reduce (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ¬ Fork.Shape T → ¬ Fork.Shape (rev T) →
      ¬ Third.Shape T → ¬ Third.Shape (rev T) →
      ¬ Wide.Shape 0 T → ¬ Wide.Shape 0 (rev T) →
      ¬ Jump.Shape T → ¬ Jump.Shape (rev T) →
      ¬ JumpSource.Shape T → ¬ JumpSource.Shape (rev T) →
      ¬ Arm.Shape 0 T → ¬ Arm.Shape 0 (rev T) →
      ¬ Arm.Mixed T → ¬ Arm.Mixed (rev T) →
      ¬ Relay.Mixed T → ¬ Relay.Mixed (rev T) →
      ¬ Drift.Covered T → ¬ Drift.Covered (rev T) →
      ¬ Covered T → ¬ Covered (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Drift.reduce
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj
  by_cases x : Covered T
  · exact embed D hk chi T x
  by_cases y : Covered (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj x y


#print axioms reduce
end BurrP1.Twin.Spine.Crook
