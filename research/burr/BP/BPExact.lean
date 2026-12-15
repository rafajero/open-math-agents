import BPSharp
namespace BurrP1.Batch.LocalMove.Distance
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {k n : ℕ} {V : Type}

theorem exactTournament (n : ℕ) :
    Tour (arena n) ∧ IsOrientedTree (line (n+4)) ∧
    (fromRel (arena n).Adj).chromaticNumber = ((2*(n+4)-2 : ℕ) : ℕ∞) ∧
    State (arena n) (line (n+4)) Set.univ true 0 (core n) (core n) old ∧
    (∀ g, full (arena n) g → n+1 ≤ changes old g) ∧
    (∃ g, full (arena n) g ∧ changes old g=n+1) := by
  let y : Room n := ⟨n+3,by omega⟩
  have fresh : y ∉ old '' core n := by rw [occupied];exact lt_irrefl _
  obtain ⟨g,hg,le⟩ := sharpUpper (arena n) (tourn n) old (stock n) (blocked n) y fresh
  exact ⟨tourn n,tree (by omega),sharpChi n,stock n,sharpLower,g,hg,le_antisymm le (sharpLower _ hg)⟩

/-- Failure of a sufficient criterion coexists with a copy of the target. -/
theorem failedRoute (hn : 0<n) :
    ¬ Flexible.Repair (arena n) (line (n+4)) ∧
    ContainsSubdigraph (arena n) (line (n+4)) := by
  obtain ⟨g,ok,_⟩ := (exactTournament n).2.2.2.2.2
  exact ⟨frozen hn,g,ok⟩

#print axioms exactTournament
#print axioms failedRoute
end BurrP1.Batch.LocalMove.Distance
