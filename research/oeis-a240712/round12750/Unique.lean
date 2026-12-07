import Phase
namespace A240712.Round12750
open A240712.Round2750

/-- A singleton intersection of the 5- and 7-masks forces all four
directions to be negative (bit 0) or all positive (bit 15). -/
theorem singleton_signs (d n i : Nat)
    (h : mask 5 (d%5) (n%5) &&& mask 7 (d%7) (n%7) = 2^i) (hi : i < 16) :
    i = 0 ∨ i = 15 := by
  have check : pool5.all (fun a => pool7.all (fun b =>
      (List.range 16).all (fun j => (a &&& b != 2^j) || (j == 0) || (j == 15)))) = true := by decide
  have mem (r : Nat) (pool : List Nat) (hr : 0 < r)
      (test : (List.range r).all (fun x => (List.range r).all (fun y =>
        pool.contains (mask r x y))) = true) : mask r (d%r) (n%r) ∈ pool := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp test (d%r)
      (List.mem_range.mpr (Nat.mod_lt _ hr))) (n%r) (List.mem_range.mpr (Nat.mod_lt _ hr))
  have z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check _
    (mem 5 _ (by decide) audit5)) _ (mem 7 _ (by decide) audit7)) i (List.mem_range.mpr hi)
  simpa [h] using z
#print axioms singleton_signs
end A240712.Round12750
