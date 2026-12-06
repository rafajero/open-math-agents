import Sumner_TwoLeafPools
namespace SumnerLocal.Round103.Fork
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000
abbrev Shape := List (Nat × Nat)
def targets := [0,1,2,3,4,5,6]
def wins (x y : Nat) : Bool := [1,2,4].contains ((y+7-x)%7)
def good (es : Shape) (p : List Nat) : Bool :=
  p.length == 7 && decide p.Nodup && p.all (· < 7) &&
  es.all fun e => wins (p.get! e.1) (p.get! e.2)
def spine (a b : Nat) : Shape :=
  ((List.range a).map fun i => (i,i+1)) ++ [(0,a+1)] ++
  ((List.range (b-1)).map fun i => (a+1+i,a+2+i))
def grow (a b : Nat) : Nat → Nat → Shape → List Shape
  | 0, _, es => [es]
  | k+1, v, es => ((List.range v).filter fun x => x != a && x != a+b).bind fun x =>
      grow a b k (v+1) (es ++ [(v,x)])
def allCases : List Shape :=
  ([1,2,3] : List Nat).bind fun a => ((List.range 7).filter fun b => a ≤ b && a+b ≤ 6).bind fun b =>
    grow a b (6-a-b) (1+a+b) (spine a b)
def failures : List Shape := [[(0,1),(0,2),(3,0),(4,0),(5,0),(6,0)],[(0,1),(0,2),(3,0),(4,3),(5,3),(6,3)],[(0,1),(0,2),(2,3),(4,2),(5,2),(6,2)]]
def images : List (List Nat) := [[],
[0, 1, 2, 5, 3, 6, 4],
[0, 1, 2, 3, 5, 6, 4],
[0, 1, 2, 3, 5, 6, 4],
[0, 1, 2, 5, 3, 4, 6],
[0, 1, 2, 5, 6, 3, 4],
[0, 1, 2, 3, 5, 6, 4],
[0, 1, 2, 3, 5, 6, 4],
[0, 1, 2, 3, 5, 4, 6],
[0, 1, 2, 3, 5, 4, 6],
[0, 1, 2, 3, 6, 4, 5],
[0, 1, 2, 3, 6, 5, 4],
[0, 1, 2, 5, 4, 3, 6],
[0, 1, 2, 5, 3, 6, 4],
[0, 1, 2, 3, 6, 5, 4],
[0, 1, 2, 3, 6, 5, 4],
[0, 1, 2, 5, 3, 4, 6],
[],
[0, 1, 2, 5, 3, 4, 6],
[0, 1, 2, 5, 4, 3, 6],
[0, 1, 2, 3, 6, 4, 5],
[0, 1, 2, 5, 3, 6, 4],
[0, 1, 2, 3, 6, 4, 5],
[0, 1, 2, 3, 6, 5, 4],
[0, 1, 2, 4, 3, 5, 6],
[0, 1, 2, 4, 3, 6, 5],
[0, 1, 2, 3, 5, 6, 4],
[0, 1, 2, 3, 5, 6, 4],
[0, 1, 2, 4, 3, 5, 6],
[0, 1, 4, 5, 6, 2, 3],
[0, 1, 2, 3, 6, 5, 4],
[0, 1, 2, 3, 6, 5, 4],
[0, 1, 2, 3, 5, 4, 6],
[0, 1, 2, 3, 6, 4, 5],
[0, 1, 2, 3, 6, 4, 5],
[0, 1, 2, 3, 6, 5, 4],
[0, 1, 2, 4, 5, 3, 6],
[0, 1, 4, 5, 2, 6, 3],
[0, 1, 2, 3, 5, 6, 4],
[0, 1, 2, 3, 5, 6, 4],
[0, 1, 4, 5, 2, 3, 6],
[],
[0, 1, 4, 5, 3, 2, 6],
[0, 1, 4, 5, 2, 3, 6],
[0, 1, 2, 3, 5, 4, 6],
[0, 1, 4, 5, 3, 6, 2],
[0, 1, 2, 6, 5, 3, 4],
[0, 1, 2, 4, 5, 3, 6],
[0, 1, 2, 3, 4, 5, 6],
[0, 1, 2, 3, 4, 6, 5],
[0, 1, 2, 3, 4, 5, 6],
[0, 1, 2, 3, 4, 6, 5],
[0, 1, 2, 3, 4, 5, 6],
[0, 1, 4, 5, 6, 2, 3],
[0, 1, 2, 3, 4, 5, 6],
[0, 1, 2, 4, 6, 5, 3],
[0, 1, 2, 3, 4, 6, 5],
[0, 1, 2, 3, 4, 6, 5],
[0, 1, 2, 6, 3, 4, 5],
[0, 1, 2, 3, 4, 6, 5],
[0, 1, 2, 3, 4, 5, 6],
[0, 1, 2, 3, 4, 6, 5],
[0, 1, 2, 3, 4, 5, 6],
[0, 1, 2, 3, 5, 6, 4],
[0, 1, 2, 3, 4, 5, 6],
[0, 1, 2, 4, 5, 3, 6],
[0, 1, 2, 4, 5, 3, 6],
[0, 1, 2, 4, 5, 6, 3],
[0, 1, 2, 4, 5, 3, 6],
[0, 1, 2, 4, 5, 6, 3],
[0, 1, 5, 2, 3, 4, 6],
[0, 1, 2, 4, 5, 6, 3],
[0, 1, 3, 2, 4, 6, 5],
[0, 1, 2, 4, 5, 3, 6],
[0, 1, 2, 4, 5, 3, 6],
[0, 1, 5, 4, 6, 2, 3],
[0, 1, 2, 4, 5, 3, 6],
[0, 1, 2, 4, 5, 6, 3],
[0, 1, 3, 2, 4, 5, 6],
[0, 1, 2, 4, 5, 6, 3],
[0, 1, 2, 4, 5, 6, 3],
[0, 1, 2, 4, 5, 6, 3],
[0, 1, 2, 3, 4, 5, 6]]
/-- Each enumerated topologically labelled prefix has an injective embedding
certificate or is one of the three displayed exceptions. -/
theorem prefix_certificates : allCases.length = images.length ∧
    (allCases.zip images).all (fun pair =>
      if pair.2.isEmpty then failures.contains pair.1 else good pair.1 pair.2) = true := by decide
/-- All permutations fixing the fork at zero fail on each exceptional shape.
Translation by the negative of the fork image preserves all Paley arcs. -/
theorem failures_normalized : failures.all (fun es =>
    ([1,2,3,4,5,6] : List Nat).permutations.all fun p => !(good es (0::p))) = true := by decide
set_option linter.hashCommand false
#print axioms prefix_certificates
#print axioms failures_normalized
end SumnerLocal.Round103.Fork
