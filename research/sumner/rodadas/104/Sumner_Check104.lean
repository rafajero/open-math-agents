import Sumner_TwoLeafPools

namespace SumnerLocal.Round104.Census

abbrev Graph := List Nat -- adjacency row bitsets on vertices 0,...,n-1
abbrev Edge := Nat × Nat
def rows (n : Nat) (es : List Edge) : Graph :=
  (List.range n).map fun x => es.foldl (fun s e => if e.1=x then s ||| 2^e.2 else s) 0
def parts (n : Nat) (es : List Edge) : List (List Nat) :=
  let v := List.range n
  let labs := es.foldl (fun (p : List Nat) e =>
    let a := p.get! e.1
    let b := p.get! e.2
    p.map fun c => if c=b then a else c) v
  labs.eraseDups.map fun c => v.filter fun x => labs.get! x == c

/-- One permitted new source sends at most one arc into each old component. -/
def masks (g : Graph) (cs : List (List Nat)) : List Nat :=
  let allMasks := cs.foldr (fun group acc =>
    (0 :: group.map (fun x => 2^x)).bind fun bit => acc.map fun m => bit+m) [0]
  ((if (g.filter (· == 0)).length < 3 then allMasks else allMasks.filter (· != 0))).mergeSort (· ≤ ·)
def word : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, base, a => a%base :: word k base (a/base)
def adjacent (i j : Nat) : Bool := [1,2,4].contains ((j+7-i)%7)
def fits (g : Graph) (key : Nat) : Bool :=
  let vs := word 7 g.length key
  decide vs.Nodup && (List.range 7).all fun i =>
    let allowed := (List.range 7).foldl (fun b j =>
      if adjacent i j then b ||| 2^(vs.get! j) else b) 0
    let r := g.get! (vs.get! i)
    (r &&& allowed) == r

def iso (n : Nat) (es : List Edge) (g : Graph) (key : Nat) : Bool :=
  let p := word n n key
  g.length == n && decide p.Nodup &&
    rows n (es.map fun e => (p.get! e.1,p.get! e.2)) == g
def innerCount (n : Nat) (es : List Edge) : Nat :=
  ((List.range n).filter fun x => 2 ≤ (es.filter fun e => e.1 == x || e.2 == x).length).length

/-- Nonnegative codes exhibit a block. Negative codes name the next
representative and give its explicit relabeling. -/
def check (n : Nat) (es : List Edge) (next : List Graph) (certs : List Int) : Bool :=
  let g := rows n es
  let ext := masks g (parts n es)
  (n < 8 || innerCount n es ≤ 4) && ext.length == certs.length &&
  (ext.zip certs).all fun entry =>
    let m := entry.1
    match entry.2 with
    | .ofNat key => fits (g++[m]) key
    | .negSucc z =>
      let extra := ((List.range n).filter m.testBit).map fun v => (n,v)
      iso (n+1) (es++extra) (next.getD (z%128) []) (z/128)

end SumnerLocal.Round104.Census
