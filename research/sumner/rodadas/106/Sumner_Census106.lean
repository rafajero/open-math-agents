import Sumner_Census105
namespace SumnerLocal.Round106.Census
open SumnerLocal.Round104.Census SumnerLocal.Round105.Census
def sk := List.range 5
def triples : List (List Nat) := sk.bind fun a => sk.bind fun b =>
  (sk.filter fun c => a<b && b<c).map fun c => [a,b,c]
def slots (g : Graph) (m : List Nat) := sk.bind fun s =>
  List.replicate ((if m.contains s then 2 else 1) - indeg g s) s
/-- When the prefix has two components only one exterior vertex can have two
successors. Drop it if it supplies one selected incidence. If it supplies two,
keep it with both destinations, necessarily in different components. -/
def exceptions (cc : List (List Nat)) (ss : List Nat) : List (List Nat) :=
  let ds := sk.filter ss.contains
  [[]] ++ (if cc.length=2 then (ds.map fun s => [s]) ++
    ds.bind (fun s => (ds.filter fun t => s<t &&
      !(cc.any fun c => c.contains s && c.contains t)).map fun t => [s,t]) else [])
def models (es : List Edge) : List Graph :=
  let g := rows 8 es
  let cc := parts 8 es
  (triples.filter (fun m => sk.all fun s => m.contains s || indeg g s ≤ 1)).bind fun m =>
    let ss := slots g m
    (exceptions cc ss).map fun ex =>
      let units := ex.foldl (fun remaining s => remaining.erase s) ss
      g ++ (units.map (fun t => 2^t)) ++
        (if ex.length=2 then [ex.foldl (fun b t => b+2^t) 0] else [])
def restored (es : List Edge) (codes : List Nat) : Bool :=
  let ms := models es
  let cc := parts 8 es
  (sinkList (rows 8 es) == sk) && (cc.length==1 || cc.length==2) &&
    ms.length==codes.length && (ms.zip codes).all (fun p => fits p.1 p.2)
end SumnerLocal.Round106.Census
