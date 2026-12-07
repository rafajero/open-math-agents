import Std
namespace A240712.Round59002

/-- (before, after) capacities of independent components. Count just the
components certified to go from capacity one to zero. -/
def units (xs : List (Nat × Nat)) : Nat :=
  (xs.filter (fun p => p.1 == 1 && p.2 == 0)).length

theorem unit_savings (xs : List (Nat × Nat))
    (h : ∀ p ∈ xs, p.2 ≤ p.1) :
    (xs.map Prod.snd).sum + units xs ≤ (xs.map Prod.fst).sum := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    by_cases e : p.1 = 1 ∧ p.2 = 0
    · simp [units, e.1, e.2] at ht ⊢
      omega
    · have b : (p.1 == 1 && p.2 == 0) = false := by simpa using e
      simp [units, b] at ht ⊢
      omega

theorem enough_units (xs : List (Nat × Nat)) (K : Nat)
    (h : ∀ p ∈ xs, p.2 ≤ p.1)
    (enough : (xs.map Prod.fst).sum + 1 ≤ K + units xs) :
    (xs.map Prod.snd).sum < K := by
  have hs := unit_savings xs h
  omega
#print axioms unit_savings
#print axioms enough_units
end A240712.Round59002
