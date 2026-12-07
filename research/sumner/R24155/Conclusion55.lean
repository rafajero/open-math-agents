import FiveCatalogue
import Rules
open Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
namespace Sumner.Round55
def Keys.count : Keys → ℕ
  | .nil => 0
  | .node _ l r => 1+l.count+r.count

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rows10_count : ((List.range 15).map (fun i => (book i).rows.count)).sum=4257 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rows11_count : ((List.range 49).map (fun i => (book (15+i)).rows.count)).sum=18800 := by decide +kernel

theorem catalogComplete {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (tree : IsOrientedTree D) {n : ℕ} (sz : Fintype.card W=n) (order : n=10 ∨ n=11)
    (five : (leaves D).card=5) : ∃ i v,coreID (n-5) i=true ∧ (book i).rows.find v=some v ∧
    ∃ (b : Bool) (e : W ≃ (Fin (n-5) ⊕ Fin 5)), ∀ x y,(reverseIf b D).Adj x y ↔
      (rowGraph (n-5) (book i).arcs v).Adj (e x) (e y) := by
  rcases order with rfl|rfl
  · exact catalog_10 D tree sz five
  · exact catalog_11 D tree sz five

/-- The only remaining premises concern embeddings of the actual catalog rows
in the host tournament and its reversal. -/
theorem embeds_of_rows {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V)
    (tree : IsOrientedTree D) {n : ℕ} (sz : Fintype.card W=n) (order : n=10 ∨ n=11)
    (five : (leaves D).card=5)
    (rows : ∀ i v, coreID (n-5) i=true → (book i).rows.find v=some v →
      ∀ b, Embeds (rowGraph (n-5) (book i).arcs v) (reverseIf b G)) : Embeds D G := by
  obtain ⟨i,v,hi,hv,b,e,iso⟩ := catalogComplete D tree sz order five
  obtain ⟨f,fi⟩ := rows i v hi hv b
  refine ⟨⟨fun w => f (e w),?_⟩,fi.comp e.injective⟩
  intro x y a
  cases b
  · exact f.map_adj' ((iso x y).mp a)
  · exact f.map_adj' ((iso y x).mp a)
end Sumner.Round55
