/-
P76, E628-364, supplementary finite test. Abstract incidence data only.
The area U consists of 0 to 6, the anchor has already been removed.
The three coordinates of each row lie in disjoint colour classes.
For the first five rows keep the three fixed columns and either 5 or 6.
For row six keep all four columns. The right side of each comparison
uses the FULL available set. No claim about Scene, Ready or chi = 8.
-/
import Init
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

example :
    let delta := fun (a b : List Nat) => (a.filter fun x => !(b.contains x)).length
    let fixed : List (List Nat × List Nat) :=
      [([0,3,6],[0,1,2]), ([1,3,6],[0,1,4]), ([2,3,6],[0,2,4]),
       ([1,4,6],[1,3,4]), ([2,4,6],[2,3,4]), ([0,5,6],[0,1,2,3])]
    let avail := fun (r : List Nat) => if r.length == 3 then 5 :: 6 :: r else r
    let pick := fun (r : List Nat) (x : Nat) => if r.length == 3 then x :: r else r
    let need := (fixed.map fun i => (fixed.map fun j => delta j.1 i.1).sum).sum
    let top := ((6 : Int) - 2*3 - 1)*24 + 3*4*7
    (fixed.all fun i => fixed.all fun j => [5,6].all fun x =>
       delta j.1 i.1 == delta (pick i.2 x) (avail j.2)) = true ∧
    need = 46 ∧ top - (need : Int) = 14 ∧ top - (need : Int) < 3*5 := by
  decide +kernel
