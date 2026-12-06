import Sumner_Check104
namespace SumnerLocal.Round105.Census
open SumnerLocal.Round104.Census

/-- In the final connected eight-vertex forest k has one incoming edge at
each unmarked leaf sink. A marked sink that is still a leaf gets a new
predecessor, with just that one outgoing edge. -/
def indeg (g : Graph) (v : Nat) := (g.filter (fun r => r.testBit v)).length
def sinkList (g : Graph) := (List.range g.length).filter fun v => g.get! v == 0
def pairs (g : Graph) : List (Nat × Nat) := (sinkList g).bind fun x =>
  ((sinkList g).filter fun y => x < y &&
    (sinkList g).all fun z => z == x || z == y || indeg g z ≤ 1).map fun y => (x,y)
def augment (g : Graph) (p : Nat × Nat) : Graph :=
  g ++ (([p.1,p.2].filter fun v => indeg g v == 1).map fun v => 2^v)
def fourStar (g : Graph) : Bool :=
  g.any fun r => (sinkList g).length == 4 &&
    (sinkList g).all (fun x => r.testBit x)
def verdict (es : List Edge) (certs : List Nat) : Bool :=
  let g := rows 8 es
  (parts 8 es).length == 1 && (sinkList g).length == 4 &&
    (fourStar g || ((pairs g).length == certs.length &&
       ((pairs g).zip certs).all fun choice => fits (augment g choice.1) choice.2))

/-- The unique minimum-order target obstruction in the order-10 census. -/
def tenTree : List Edge := [(0,1),(0,2),(0,3),(0,4),(5,0),(6,1),(7,2),(8,5),(9,8)]
def terminalMask (g : Graph) (s : Nat) : Bool :=
  (List.range g.length).all fun x => !s.testBit x || ((g.get! x &&& s) == g.get! x)
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem forced_center :
    (List.range 1024).all (fun s => !(terminalMask (rows 10 tenTree) s) ||
      ((List.range 10).filter s.testBit).length != 7 || (s &&& 31) == 31) = true := by decide
theorem paley_degree : (List.range 7).all
    (fun x => ((List.range 7).filter (adjacent x)).length == 3) = true := by decide
theorem example_profile : innerCount 10 tenTree = 5 ∧
    sinkList (rows 10 tenTree) = [1,2,3,4] ∧
    ((sinkList (rows 10 tenTree)).filter (fun v => indeg (rows 10 tenTree) v == 1)) = [3,4] := by decide
set_option linter.hashCommand false
#print axioms forced_center
#print axioms paley_degree
#print axioms example_profile
end SumnerLocal.Round105.Census
