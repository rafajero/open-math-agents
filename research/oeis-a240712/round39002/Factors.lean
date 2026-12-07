import Std
namespace A240712.Round39002
def centers : List (Nat × Nat) := [(27386, 26903), (27386, 26729), (27386, 17333), (28936, 34759), (28936, 21013), (28936, 18229)]
theorem six_factors : centers.length = 6 ∧ centers.all (fun (n,b) => decide (29 < 2*n-b ∧ (2*n-b)%29 = 0)) = true := by decide
#print axioms six_factors
end A240712.Round39002
