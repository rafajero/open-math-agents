import Std
namespace A240712.Round159002

/-- Signed component balances add up to their gains less their deficits. -/
theorem split (xs : List Int) :
    xs.sum = (xs.map (fun x => max x 0)).sum - (xs.map (fun x => max (-x) 0)).sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    by_cases h : 0 ≤ x
    · rw [Int.max_eq_left h, Int.max_eq_right (by omega : -x ≤ 0)]
      omega
    · rw [Int.max_eq_right (by omega : x ≤ 0), Int.max_eq_left (by omega : 0 ≤ -x)]
      omega

theorem enough (xs : List Int) (single pairs : Int)
    (available : single + pairs ≤ (xs.map (fun x => max x 0)).sum)
    (surplus : (xs.map (fun x => max (-x) 0)).sum < single + pairs) : 0 < xs.sum := by
  have := split xs
  omega

#print axioms split
#print axioms enough
end A240712.Round159002
