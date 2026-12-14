import SpineComb
import MixedRemaining

namespace BurrP1.Twin.Spine
open SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

def Residual : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ Comb T → ¬ Comb (rev T) → ContainsSubdigraph D T

theorem viaResidual (rest : Residual) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Thirteen.viaRemaining
  intro k hk V _ D chi T tree mixed far
  by_cases f : Fits T
  · exact bound D chi T f
  by_cases g : Fits (rev T)
  · exact dual D chi T g
  by_cases a : Comb T
  · exact comb D hk chi T a
  by_cases b : Comb (rev T)
  · exact combDual D hk chi T b
  exact rest k hk V D chi T tree mixed far f g a b

theorem restricted (allTrees : type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main) :
    Residual := by
  intro k hk V inst D chi T tree _ _ _ _ _ _
  exact @allTrees k hk V inst D chi T tree

#print axioms viaResidual
#print axioms restricted
end BurrP1.Twin.Spine
