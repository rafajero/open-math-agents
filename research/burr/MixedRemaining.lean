import MixedBound
import BurrAntidirected

namespace BurrP1.Twin.Thirteen
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical

def Hub {k : ℕ} (T : Digraph (Fin k)) : Prop :=
  ∃ r s a b i j : ℕ, ∃ e : Fin k ≃ Tree r s a b i j,
    ∃ p : Fin a → Fin r, ∃ q : Fin b → Fin s,
      Function.Surjective p ∧ Function.Surjective q ∧
      (∀ u v, T.Adj u v → Edge p q (e u) (e v)) ∧ 0 < r+i ∧ 0 < s+j

def Remaining : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Hub T → ContainsSubdigraph D T

theorem viaRemaining (remaining : Remaining) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Twelve.viaMixed
  intro k hk V _ D chi T tree path
  by_cases h : Hub T
  · obtain ⟨r,s,a,b,i,j,e,p,q,hp,hq,shape,pr,ps⟩ := h
    exact radiusTwo k D chi T e p q hp hq shape pr ps
  exact remaining k hk V D chi T tree path h

/-- A local obstruction to extending an embedding at a prescribed centre.
    Two further children on v would require two distinct extra successors.
    No assumption here says that all possible centre images are obstructed. -/
theorem noFork {V : Type} (A : V → V → Prop) (x : V)
    (scarce : ∀ q v, A x q → A v q → v ≠ x →
      ∀ y z, A v y → A v z → y ≠ q → z ≠ q → y = z) :
    ¬ ∃ q v y z, A x q ∧ A v q ∧ v ≠ x ∧ A v y ∧ A v z ∧
      y ≠ q ∧ z ≠ q ∧ y ≠ z := by
  rintro ⟨q,v,y,z,hx,hv,hne,hy,hz,ny,nz,d⟩
  exact d (scarce q v hx hv hne y z hy hz ny nz)
#print axioms viaRemaining
#print axioms noFork
end BurrP1.Twin.Thirteen
