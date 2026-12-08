import Index90
import ProjectBridge
open Finset
namespace Sumner90

/-- Each labelled representative embeds into every order-22 tournament in the five exact semidegree bands. -/
theorem catalogueHom {id : Nat} {E : SumnerCatalogue90.Arcs}
    (member : (id, E) ∈ SumnerCatalogue90.catalogue)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (tour : G.IsTournament) (order : Fintype.card V = 22)
    (s : Nat) (lo : 2 ≤ s) (hi : s ≤ 6) (ex : Choose84.Exact G.Adj univ s) :
    ∃ f : Digraph.Hom (graphOfArcs E) G, Function.Injective f := by
  exact toInjectiveHom G E (SumnerCatalogue90.embedding member G.Adj tour univ
    (by simpa using order) s lo hi ex)

#print axioms catalogueHom
end Sumner90
