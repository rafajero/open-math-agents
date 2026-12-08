import CatalogueHom90
import MeanCatalogue202
open Finset
namespace Front202
abbrev Entry := Catalogue99.Entry
def Holds (p : Entry) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj], G.IsTournament → Fintype.card V=22 → ∀ (s : Nat), 2≤s → s≤6 → Choose84.Exact G.Adj univ s → ∃ f : Digraph.Hom (Sumner90.graphOfArcs p.2) G, Function.Injective f
def Covers (ps : List Entry) := ∀ p ∈ ps, Holds p
theorem nil : Covers [] := by simp [Covers]
theorem add {p : Entry} {ps : List Entry} (h : Holds p) (hs : Covers ps) : Covers (p :: ps) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|r
  · exact h
  · exact hs q r
theorem join {ps qs : List Entry} (a : Covers ps) (b : Covers qs) : Covers (ps++qs) := by
  intro p hp
  rcases List.mem_append.mp hp with l|r
  · exact a p l
  · exact b p r
theorem old719 : Covers SumnerCatalogue90.catalogue := by
  rintro ⟨i,E⟩ hi V fv dv G rel t sz s lo hi' ex
  exact Sumner90.catalogueHom hi G t sz s lo hi' ex
theorem old1746 : Covers MeanCatalogue202.catalogue := by
  intro p hp V fv dv G rel t sz s lo hi ex
  exact MeanCatalogue202.complete p hp V G t sz
end Front202
