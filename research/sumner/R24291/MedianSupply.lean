import FanReservoir
open Finset
namespace SumnerLowDegree.MedianSupply

/-- For each moved vertex, later outsiders split into later moved vertices,
wins, and losses. An incoming neighbour either loses or wins against it.
The pivot beats the moved vertex. -/
theorem move_one {inside outside moved gain loss toI toO : ℕ}
    (suffix : outside + 1 ≤ inside)
    (o : moved + toO ≤ outside)
    (wins : loss = toO + toI)
    (crossing : gain + loss + moved = inside + outside + 1) :
    loss + moved + 2 ≤ gain + 2 * toI := by omega

/-- Summing the crossing inequalities forces a large individual degree.
The order on the moved vertices is preserved. -/
theorem high_entry {V : Type} (T : Finset V) (gain loss rank d : V → ℕ)
    (pos : 0 < T.card)
    (count : 2 * (∑ x ∈ T, rank x) + T.card = T.card * T.card)
    (localMove : ∀ x ∈ T, loss x + rank x + 2 ≤ gain x + 2 * d x)
    (optimal : ∑ x ∈ T, gain x ≤ ∑ x ∈ T, loss x) :
    ∃ x ∈ T, T.card + 3 ≤ 4 * d x := by
  by_contra! bad
  have le := sum_le_sum localMove
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at le
  have lt : (∑ x ∈ T, 4 * d x) < ∑ _x ∈ T, (T.card + 3) :=
    sum_lt_sum_of_nonempty (card_pos.mp pos) bad
  simp only [sum_const, smul_eq_mul, ← mul_sum, Nat.mul_add] at lt
  omega

/-- A path of r consecutive vertices has s-r+1 candidate ends. The
recursive allocation and previously unavailable entries both count. -/
theorem reserve_entry {s r hits blocked spent : ℕ}
    (_fits : r ≤ s) (degree : s - r + 4 ≤ 4 * hits)
    (budget : 4*(blocked+spent) ≤ s-r+3) :
    blocked+spent < hits := by omega

theorem carry {s r blocked spent : ℕ} (four : 4 ≤ r)
    (fits : r ≤ s) (budget : 4*(blocked+spent) ≤ s-r+3) :
    4*(blocked+spent+1) ≤ s+3 := by omega

/-- When only a final partial path is needed, stop at the reserve. -/
theorem final_step {s blocked : ℕ} (take : 4*blocked < s) :
    4*(blocked+1) ≤ s+3 ∧ 4*blocked+4 ≤ s-(s-4*blocked)+4 := by omega

theorem sufficient_mass {s arms total blocked : ℕ} (long : 5*arms ≤ total)
    (half : 2*s ≤ total + 4*blocked) :
    s ≤ total-arms+4*blocked := by omega

#print axioms move_one
#print axioms high_entry
#print axioms reserve_entry
#print axioms carry
#print axioms final_step
#print axioms sufficient_mass
end SumnerLowDegree.MedianSupply

namespace SumnerLowDegree.MedianSupply
/-- With a pending connector x and j later arms, the sum over x and
the p+1 possible ends gives a vertex with at least j+2 successors. -/
theorem with_connector {p j entries : ℕ}
    (tail : 4*j ≤ p) (bound : p+5 ≤ 4*entries) : j+1 < entries := by omega

theorem without_connector {p j entries : ℕ}
    (tail : 4*j ≤ p) (bound : p+4 ≤ 4*entries) : j < entries := by omega

theorem last_block {s r remaining capacity : ℕ}
    (fits : s ≤ r+capacity) (_positive : 0 < r)
    (take : remaining = s - min s r) :
    remaining ≤ capacity ∧ (remaining = 0 ∨ remaining + r = s) := by omega

/-- A chain of d branching vertices costs d-1, capped also by the
number of peripheral arms. -/
theorem chain_mass {d tips extra : ℕ} (pos : 1 ≤ d)
    (enough : d ≤ tips) (bound : extra ≤ d-1) :
    2*extra + 1 ≤ d + tips := by omega

theorem sum_chains {a e : List ℕ}
    (paired : List.Forall₂ (fun x y => 2*x ≤ y) e a) :
    2*e.sum ≤ a.sum := by
  induction paired with
  | nil => simp
  | cons h _ ih => simp only [List.sum_cons]; omega

#print axioms with_connector
#print axioms without_connector
#print axioms last_block
#print axioms chain_mass
#print axioms sum_chains
end SumnerLowDegree.MedianSupply
