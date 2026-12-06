import Sumner_Ports107
open SumnerLocal.Round104.Census
namespace SumnerLocal.Round107.Host
open SumnerLocal.Round107.Ports
def parents := [22,44,88,49,98,69,11]
def reserves (j : Nat) := (List.range 128).filter fun z => wt z == 2*j &&
  (List.range 7).all (fun i => z.testBit i || j ≤ wt ((parents.get! i) &&& z))
def types := (List.range 127).filter fun s => parents.all fun r => (r &&& s) != 0
def badCount (j s : Nat) := ((reserves j).filter fun z => wt (s &&& z) < j).length
theorem cost_profile : (reserves 2).length=14 ∧ (reserves 3).length=7 ∧
    types.all (fun s => ((badCount 2 s == 0 && badCount 3 s == 0) || wt s ≤ 4) &&
       ((badCount 3 s == 0) || (wt s == 3 && badCount 3 s ≤ 3))) = true := by decide

def sample := [11,22,45,51,63,71,89,98]
def sampleRows := (List.range 15).map fun i =>
  (List.range 15).foldl (fun row j =>
    let arc := if i<7 then
       (if j<7 then (parents.get! i).testBit j else !(sample.get! (j-7)).testBit i)
      else if j<7 then (sample.get! (i-7)).testBit j
      else if i=j then false else
        let a := min i j - 7
        let b := max i j - 7
        let k := a*(15-a)/2 + (b-a-1)
        ((102018773:Nat).testBit k == (i<j))
    if arc then row+2^j else row) 0
def quartets15 := (List.range 15).bind fun a => ((List.range a).bind fun b =>
    ((List.range b).bind fun c => ((List.range c).map fun d => 2^a+2^b+2^c+2^d : List Nat)))
def valid4 (z : Nat) := (List.range 15).all fun i =>
    z.testBit i || 2 ≤ ((List.range 15).filter fun j => z.testBit j && (sampleRows.get! i).testBit j).length
set_option maxRecDepth 150000
set_option maxHeartbeats 300000000
theorem sample_cost : (sample.map (fun s => 7-wt s)).sum=25 ∧ sample.length=8 ∧
    sample.all (fun s => types.contains s && sample.all (fun t => (s &&& t) != 0)) = true := by decide
theorem sample_matrix : sampleRows = [16662, 8748, 25816, 21809, 21218, 12741, 3979, 21771, 14870, 5293, 10547, 703, 27719, 2777, 12130] := by decide
theorem no_transferable_quartet : (quartets15.filter (fun z => 2 ≤ wt (z &&& 127))).all
    (fun z => !valid4 z) = true := by decide
set_option linter.hashCommand false
#print axioms cost_profile
#print axioms sample_cost
#print axioms sample_matrix
#print axioms no_transferable_quartet
end SumnerLocal.Round107.Host
