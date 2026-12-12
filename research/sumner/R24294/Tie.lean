import FanSaturation

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.GreedyPool
open Degrees

/-- In the tight pool after choosing `b`, a capped maximum score forces
regularity. A vertex that beats `b` can then be chosen at maximum score. -/
theorem regular_pool_tie {V : Type} [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (tour : G.IsTournament)
    {T : Finset V} {a b : V} {d : ℕ} (size : T.card = 2 * d + 3)
    (outside : b ∉ T) (previous : (out G.Adj T b).card ≤ d + 2)
    (maximal : ∀ x ∈ T, (out G.Adj T x).card ≤ (out G.Adj T a).card)
    (cap : (out G.Adj T a).card ≤ d + 1) :
    (∀ x ∈ T, (out G.Adj T x).card = d + 1) ∧
      ∃ x ∈ T, G.Adj x b ∧ ∀ y ∈ T, (out G.Adj T y).card ≤ (out G.Adj T x).card := by
  have saturated := FanSaturation.saturated_low_block G.Adj tour
    (Subset.rfl : T ⊆ T) (k := d + 2) (by omega)
    (fun x hx => Nat.lt_succ_of_le ((maximal x hx).trans cap))
  have regular (x : V) (hx : x ∈ T) : (out G.Adj T x).card = d + 1 := by
    have := (saturated x hx).1
    omega
  refine ⟨regular, ?_⟩
  have exists_incoming : ∃ x ∈ T, G.Adj x b := by
    by_contra! missing
    have all_out : out G.Adj T b = T :=
      filter_true_of_mem fun x hx =>
        (tour.2 b x (fun eq => outside (eq.symm ▸ hx))).2 (missing x hx)
    rw [all_out, size] at previous
    omega
  obtain ⟨x, hx, hxb⟩ := exists_incoming
  exact ⟨x, hx, hxb, fun y hy => le_of_eq ((regular y hy).trans (regular x hx).symm)⟩

#print axioms regular_pool_tie
end SumnerLowDegree.GreedyPool
