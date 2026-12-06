import Sumner_Star110

namespace SumnerLocal.Round140.Palette
def wt (s : Nat) := ((List.range 4).filter (fun j => s.testBit j)).length
def rows := (List.range 16).filter fun s => 0 < s && wt s ≤ 2
def triples := rows.bind fun a => rows.bind fun b => rows.filterMap fun c =>
  if a ≤ b && b ≤ c && wt a + wt b + wt c ≤ 5 &&
      wt (a &&& b) ≤ 1 && wt (a &&& c) ≤ 1 && wt (b &&& c) ≤ 1 then
    some [a,b,c] else none
def palettes : List (List Nat) := [[0, 3, 4, 5, 6, 2, 1], [0, 1, 3, 4, 5, 6, 2], [0, 1, 2, 5, 6, 3, 4], [0, 1, 4, 5, 6, 2, 3], [0, 3, 5, 6, 1, 2, 4], [0, 1, 6, 3, 4, 5, 2], [0, 1, 5, 2, 6, 3, 4], [0, 3, 2, 1, 5, 4, 6], [0, 1, 2, 4, 6, 5, 3], [0, 1, 3, 6, 5, 4, 2], [0, 1, 2, 5, 6, 4, 3], [0, 1, 3, 5, 2, 6, 4], [0, 3, 1, 5, 2, 6, 4], [0, 1, 2, 4, 3, 6, 5], [0, 1, 3, 6, 2, 5, 4], [0, 1, 4, 6, 3, 5, 2], [0, 3, 1, 2, 4, 6, 5], [0, 1, 2, 3, 4, 6, 5], [0, 1, 3, 2, 4, 6, 5], [0, 1, 3, 2, 5, 4, 6], [0, 1, 3, 6, 4, 5, 2], [0, 1, 5, 3, 4, 2, 6], [0, 1, 6, 3, 2, 5, 4], [0, 1, 6, 3, 5, 4, 2], [0, 3, 1, 4, 5, 6, 2], [0, 3, 4, 5, 1, 6, 2], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 5, 6, 3], [0, 1, 3, 6, 2, 4, 5], [0, 1, 5, 2, 3, 6, 4], [0, 1, 5, 4, 6, 2, 3], [0, 1, 6, 2, 3, 4, 5], [0, 1, 6, 3, 2, 4, 5], [0, 3, 4, 5, 1, 2, 6], [0, 3, 4, 5, 2, 6, 1]]
def legal (r f : List Nat) : Bool :=
  f.length == 7 && f.Nodup && f.all (fun v => v < 7) &&
  (List.range 3).all (fun i => (List.range 4).all (fun j =>
    !((r.get! i).testBit j) ||
      SumnerLocal.Round104.Census.adjacent (f.get! (i+4)) (f.get! j)))
set_option maxRecDepth 200000
set_option maxHeartbeats 300000000
theorem all_four_sink_patterns :
    triples.length = 140 ∧ triples.all (fun r => palettes.any (legal r)) = true := by decide
set_option linter.hashCommand false
#print axioms all_four_sink_patterns
end SumnerLocal.Round140.Palette
