import Std
namespace A240712.Round37002
/-- Maximum independent set size on a path; true means surviving. -/
def cap : List Bool → Nat
  | [] => 0
  | [v] => if v then 1 else 0
  | a :: b :: xs => max (cap (b :: xs)) (if a then 1 + cap xs else 0)
theorem drop1 : ∀ (d1 : Bool), (cap [!d1] < 1) ↔ (d1) = true := by decide
#print axioms drop1
theorem drop2 : ∀ (d1 d2 : Bool), (cap [!d1, !d2] < 1) ↔ (d1 && d2) = true := by decide
#print axioms drop2
theorem drop3 : ∀ (d1 d2 d3 : Bool), (cap [!d1, !d2, !d3] < 2) ↔ (d1 || d3) = true := by decide
#print axioms drop3
theorem drop4 : ∀ (d1 d2 d3 d4 : Bool), (cap [!d1, !d2, !d3, !d4] < 2) ↔ ((d1 && d2) || (d1 && d4) || (d3 && d4)) = true := by decide
#print axioms drop4
end A240712.Round37002
