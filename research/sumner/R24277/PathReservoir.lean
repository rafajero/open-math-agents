import RedeiPath433
import RigidRoot
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.RemoteBranch

/-- A directed path, or any subgraph of such a path, fits in a tournament
pool of its own order. No symmetry or half-size hypothesis is needed. -/
theorem embeds_path_in_pool {W V : Type} [DecidableEq W] [DecidableEq V]
    {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] (tour : G.IsTournament)
    (C : Finset W) (R : Finset V) (fits : C.card ≤ R.card)
    (index : C ↪ Fin C.card)
    (arcs : ∀ x y : C, D.Adj x.val y.val → (index x).val+1=(index y).val) :
    Embeds (RigidRoot.onSet D C) (RigidRoot.onSet G R) := by
  obtain ⟨f,fi,into,path⟩ := RedeiPath.directedPath tour R C.card fits
  let g : RigidRoot.onSet D C →g RigidRoot.onSet G R :=
    ⟨fun x => ⟨f (index x),into _⟩,fun e => path _ _ (arcs _ _ e)⟩
  exact ⟨g,fun _ _ e => index.injective (fi (congrArg Subtype.val e))⟩

#print axioms embeds_path_in_pool
end SumnerLowDegree.RemoteBranch
