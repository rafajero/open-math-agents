import Std
namespace A240712.Round139002

/-- Each row is (number of divisor events, number of forest edge credits).
The second hypothesis is the acyclicity consequence used in Round26. -/
theorem corrected (rs : List (Nat × Nat))
    (valid : ∀ r ∈ rs, r.1 ≠ 0 → r.2 < r.1)
    (empty : ∀ r ∈ rs, r.1 = 0 → r.2 = 0) :
    rs.length + (rs.map Prod.snd).sum ≤
      (rs.filter (fun r => r.1 == 0)).length + (rs.map Prod.fst).sum := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have hv := valid r (by simp)
    have he := empty r (by simp)
    have ht := ih (fun q hq => valid q (by simp [hq])) (fun q hq => empty q (by simp [hq]))
    by_cases h : r.1 = 0
    · simp [h,he h]; omega
    · simp [h]; have := hv h; omega

theorem sufficient (N credit incidence K J : Nat)
    (bound : N + credit ≤ K + incidence)
    (gain : J + incidence < N + credit) : J < K := by omega
#print axioms corrected
#print axioms sufficient
end A240712.Round139002
