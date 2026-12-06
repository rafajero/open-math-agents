import Sumner_Check104
namespace SumnerLocal.Round107.Ports
open SumnerLocal.Round104.Census
def atMask (m : Nat) (v : Nat) := m.testBit v
def wt (m : Nat) := ((List.range 7).filter (atMask m)).length
def ports (es : List Edge) : List Nat :=
  (List.range 128).filter fun z =>
    (parts 7 es).all (fun c => (c.filter (atMask z)).length == 1) &&
    ((List.range 7).filter (fun x =>
      !(es.any fun e => e.1 == x) &&
      ((es.filter (fun e => e.2 == x)).length + (if z.testBit x then 1 else 0) == 1))).length ≤ 2
/-- Check a colouring of a seven-forest with all marked attachment vertices
in the target mask. A word stores the image colour of each vertex in base 7. -/
def painted (es : List Edge) (z target key : Nat) : Bool :=
  let w := word 7 7 key
  decide w.Nodup && es.all (fun e => adjacent (w.get! e.1) (w.get! e.2)) &&
    (List.range 7).all (fun x => !z.testBit x || target.testBit (w.get! x))
def checkMarks (es : List Edge) (c : List (Nat × List (Nat × Nat))) : Bool :=
  (c.map Prod.fst == ports es) &&
    c.all (fun entry => !entry.2.isEmpty && entry.2.all (fun p => painted es entry.1 p.1 p.2))
end SumnerLocal.Round107.Ports
