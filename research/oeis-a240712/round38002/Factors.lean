import Std
namespace A240712.Round38002
def witnesses : List (Nat × Nat) := [(44159, 29), (35111, 29), (26237, 29), (18059, 29), (48119, 31), (26171, 31), (20219, 31), (43499, 37), (27737, 37), (24407, 37)]
/-- The ten reflected centers have the stated proper divisors. -/
theorem factors : witnesses.length = 10 ∧ witnesses.all (fun (b,f) => decide (1 < f ∧ f < 68548-b ∧ (68548-b)%f = 0)) = true := by decide
#print axioms factors
end A240712.Round38002
