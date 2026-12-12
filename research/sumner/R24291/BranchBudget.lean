import FanReservoir
open Finset
namespace SumnerLowDegree.BranchBudget

/-- Counting the arcs induced by the low-degree set. -/
theorem scarce {n j : ℕ} (scores : n*(n-1) ≤ 2*(n*j)) :
    n ≤ 2*j+1 := by
  by_cases h : n = 0
  · omega
  rw [show 2*(n*j) = n*(2*j) by ac_rfl] at scores
  have := Nat.le_of_mul_le_mul_left scores (Nat.pos_of_ne_zero h)
  omega

theorem safe_count {j s d : ℕ} (residual : 2 ≤ s)
    (supply : s + 6*j + 2 ≤ 2*d) : j + (2*j+1) < d := by omega

theorem choose_safe {V : Type} [DecidableEq V] (N U P : Finset V) (j : ℕ)
    (supply : j + (2*j+1) < N.card) (used : U.card ≤ j)
    (protect : P.card ≤ 2*j+1) : ∃ w ∈ N, w ∉ U ∧ w ∉ P := by
  by_contra! h
  have sub : N ⊆ U ∪ P := by
    intro w hw
    by_cases a : w ∈ U
    · exact mem_union_left _ a
    · exact mem_union_right _ (h w hw a)
  have := (card_le_card sub).trans (card_union_le U P)
  omega

/-- A guarded last neighbour suffices for a further step. -/
theorem preserve_supply {V : Type} [DecidableEq V] (N U P : Finset V) (w : V)
    (before : ∃ v ∈ N, v ∉ U)
    (guarded : (∀ v ∈ N, v ∉ U → v = w) → w ∈ P)
    (safe : w ∉ P) : ∃ v ∈ N, v ∉ insert w U := by
  obtain ⟨v,hv,hu⟩ := before
  by_cases e : v = w
  · by_contra! bad
    exact safe (guarded (fun x hx h => (mem_insert.mp (bad x hx)).resolve_right h))
  · exact ⟨v,hv,fun h => (mem_insert.mp h).elim e hu⟩

/-- Dummy source above all positions of the core. -/
theorem dummy_source {n E H B tips : ℕ} (size : H ≤ n)
    (centers : H = B+tips) (branching : B < tips)
    (budget : E < B) :
    (n+E+1) + (n+E+1-(H+1)) - 1 ≤ 2*n-2 := by omega

#print axioms scarce
#print axioms safe_count
#print axioms choose_safe
#print axioms preserve_supply
#print axioms dummy_source
end SumnerLowDegree.BranchBudget

namespace SumnerLowDegree.BranchBudget

theorem general_source {n E H : ℕ} (size : H ≤ n) (parents : 2*E+2 ≤ H) :
    (n+E+1) + (n+E+1-(H+1)) - 1 ≤ 2*n-2 := by omega

theorem pure_remainder {K s g S : ℕ} (high : 1 ≤ g)
    (mass : 7*g ≤ K) (maximum : 2*(K+s) ≤ K+g+S+1) :
    2*s ≤ S := by omega

theorem mixed_remainder {M s J rest taken : ℕ}
    (space : M+2+rest ≤ J+s) (mixed : s < M)
    (used : taken+s ≤ M+2) :
    M+1-s < J ∧ rest ≤ J-taken := by omega

#print axioms general_source
#print axioms pure_remainder
#print axioms mixed_remainder
end SumnerLowDegree.BranchBudget
