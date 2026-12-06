import Sumner_TwoLeafPools
namespace SumnerLocal.Round106
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- The finite outgoing-neighbour sets of the directed graph. -/
def sinks (r : V → Finset V) := univ.filter fun x => r x = ∅
def incoming (r : V → Finset V) (s : V) := (univ.filter fun x => s ∈ r x).card
def small (r : V → Finset V) (K : Finset V) :=
  univ.filter fun x => (r x).Nonempty ∧ r x ⊆ K ∧ (r x).card ≤ 2

theorem incidence (r : V → Finset V) (K : Finset V) :
    ∑ x, ((r x) ∩ K).card = ∑ s ∈ K, incoming r s := by
  calc
    _ = ∑ x, ∑ s ∈ K, (if s ∈ r x then 1 else 0 : Nat) := by
      apply sum_congr rfl
      intro x _
      rw [sum_boole]
      congr 1
      ext s
      simp [and_comm]
    _ = _ := by rw [sum_comm]; simp [sum_boole,incoming]

/-- Twice the sink incidences cost at most three times the total excess
outdegree plus two per vertex of positive degree at most two pointing only
to sinks. This formulation also works with an arbitrary target set K. -/
theorem counting_bound (r : V → Finset V) (K : Finset V)
    (treeBudget : (∑ x, (r x).card) + 1 = Fintype.card V) :
    2 * (∑ s ∈ K, incoming r s) + 3 ≤
      3 * (sinks r).card + 2 * (small r K).card := by
  classical
  have point (x : V) :
      2*((r x) ∩ K).card + 3*(if r x = ∅ then 0 else 1) ≤
      3*(r x).card + 2*(if (r x).Nonempty ∧ r x ⊆ K ∧ (r x).card ≤ 2 then 1 else 0) := by
    by_cases he : r x = ∅
    · simp [he]
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    by_cases sub : r x ⊆ K
    · rw [inter_eq_left.mpr sub,if_neg he]
      by_cases h : (r x).card ≤ 2
      · simp [nonempty_iff_ne_empty.mpr he,sub,h]; omega
      · simp [h]; omega
    · have lt : ((r x) ∩ K).card < (r x).card := card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left _ _,fun e => sub (inter_eq_left.mp e)⟩)
      simp [he,sub]; omega
  have total := sum_le_sum (s:=univ) (fun x _ => point x)
  simp only [sum_add_distrib,← mul_sum] at total
  have hn : (∑ x : V, if r x = ∅ then 0 else 1 : Nat) =
      (sinks r)ᶜ.card := by
    rw [show (fun x : V => if r x = ∅ then (0:Nat) else 1) =
        (fun x => if r x ≠ ∅ then 1 else 0) by funext x; split <;> simp_all, sum_boole]
    change (univ.filter (fun x : V => r x ≠ ∅)).card = _
    apply congrArg Finset.card
    ext x
    simp [sinks]
  rw [hn,card_compl,incidence,sum_boole] at total
  have cap : (sinks r).card ≤ Fintype.card V := card_le_univ _
  change 2*(∑ s ∈ K, incoming r s) + 3*(Fintype.card V - (sinks r).card) ≤ 3 * (∑ x, (r x).card) + 2*(small r K).card at total
  omega

theorem sink_lower (r : V → Finset V) (K : Finset V)
    (pos : ∀ x ∈ K, 0 < incoming r x)
    (leaves : (K.filter fun x => incoming r x = 1).card = 2) :
    2*K.card ≤ (∑ x ∈ K, incoming r x) + 2 := by
  have h := sum_le_sum (s:=K) (f:=fun _ => (2:Nat))
    (g:=fun x => incoming r x + if incoming r x=1 then 1 else 0) (by
      intro x hx
      have := pos x hx
      dsimp only
      split <;> omega)
  simpa [sum_add_distrib,sum_boole,leaves,Nat.mul_comm] using h

theorem choose_small (r : V → Finset V)
    (treeBudget : (∑ x, (r x).card) + 1 = Fintype.card V)
    (pos : ∀ x ∈ sinks r, 0 < incoming r x)
    (leaves : ((sinks r).filter fun x => incoming r x = 1).card = 2) :
    (5 = (sinks r).card → 2 ≤ (small r (sinks r)).card) ∧
    (6 = (sinks r).card → 3 ≤ (small r (sinks r)).card) := by
  have := counting_bound r (sinks r) treeBudget
  have := sink_lower r (sinks r) pos leaves
  constructor <;> intro h <;> omega

set_option linter.hashCommand false
#print axioms incidence
#print axioms counting_bound
#print axioms sink_lower
#print axioms choose_small
end SumnerLocal.Round106
