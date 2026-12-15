import BNAll
import ForkBound
import DualSecond

namespace BurrP1.Twin.Spine.Fresh
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}

/-- A directed spine with one extra outgoing branch, and any incoming leaves. -/
def Family (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    1 ≤ r.val ∧ ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

theorem allForks (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Family T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,hr,arcs⟩ := shape
  by_cases h : r.val = 1
  · refine Fork.embed D hk chi T ⟨c,d,e,u,by omega,?_⟩
    suffices ∀ i j, Wide.Edge r u i j → Fork.Edge u i j from
      fun x y a => this _ _ (arcs x y a)
    rintro ((j|j)|z) ((i|i)|w) <;> simp [Wide.Edge, Wide.Link, Fork.Edge, Fork.Link]
    rintro rfl
    exact h
  by_cases s : r.val = 2
  · refine Bridge.second D hk chi T ⟨c,d,e,u,by omega,?_⟩
    suffices ∀ i j, Wide.Edge r u i j → Third.Edge u i j from
      fun x y a => this _ _ (arcs x y a)
    rintro ((j|j)|z) ((i|i)|w) <;> simp [Wide.Edge, Wide.Link, Third.Edge, Third.Link]
    rintro rfl
    exact s
  exact contain D hk chi T ⟨c,d,e,u,r,by omega,arcs⟩

theorem allForksDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Family (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := allForks (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms allForks
#print axioms allForksDual

end BurrP1.Twin.Spine.Fresh
