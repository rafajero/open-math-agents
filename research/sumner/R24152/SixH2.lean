import Catalogue
import Unify
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
namespace Sumner.Round52
theorem exhaustive : Exhaustive := by
  intro m lo hi s mem
  have pick (l : List Entry) (h : s ∈ (l.map Entry.tag).toFinset) : ∃ row : Entry, row.tag=s := by
    obtain ⟨r,_,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact ⟨r,eq⟩
  have casesM : m=2 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
  rcases casesM with rfl|rfl|rfl|rfl
  · exact pick entries2 (cover2 mem)
  · exact pick entries3 (cover3 mem)
  · exact pick entries4 (cover4 mem)
  · exact pick entries5 (cover5 mem)

theorem embeds_six {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (tree : IsOrientedTree D) (hV : Fintype.card V=2*n-2)
    (t : G.IsTournament) (hk : (leaves D).card=6) (hn : 11≤n) (cap : n≤14)
    (hs : semi G (n-5)) : Embeds D G :=
  embedFromCatalogue exhaustive hW tree hV t hk hn cap hs
end Sumner.Round52
