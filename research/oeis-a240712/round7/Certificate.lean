import Lean

namespace A240712.Cert11
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def period := 2310
def full := (1 <<< period) - 1
def mask (ok : Nat → Bool) : Nat :=
  (List.range period).reverse.foldl (fun a x => (a <<< 1) + (if ok x then 1 else 0)) 0
def unit (x : Nat) : Bool := Nat.gcd x period == 1
def anchor := mask (fun x => unit x && unit (x+6))
def complement := mask (fun x => unit (period-x) && unit (period-x+12))
def rotate (a s : Nat) := ((a <<< s) &&& full) ||| (a >>> (period-s))
/-- Bit i is set iff an input bit is set between positions i and i+k-1.
The caller supplies two consecutive copies of the period. -/
def cover (a k : Nat) : Nat → Nat
  | 0 => 0
  | fuel+1 =>
  if k ≤ 1 then (if k=0 then 0 else a) else
    let h := k/2
    let c := cover a h fuel
    let both := c ||| (c >>> h)
    if k%2=0 then both else both ||| (a >>> (k-1))
def covers (a k : Nat) := (cover (a ||| (a <<< period)) k 12 &&& full) == full
def check (base neg : Nat) (n : Nat) : Bool :=
  let branch := fun j => rotate neg ((2*n+period-6*j)%period)
  let a := branch 0
  let b := branch 1
  let c := branch 2
  let d := branch 3
  let m := if [1,2].contains ((2*n)%5) then c else b
  let fixed := base &&& a
  let free := base &&& (a ||| b ||| c ||| d)
  let triple := fixed &&& m &&& d
  covers fixed 420 && covers free 138 && covers triple 1050 &&
    (n != 73 || !covers fixed 419) &&
    (n != 4 || !covers free 137) &&
    (n != 1 || !covers triple 1049)
def certificate := (List.range 1155).all (check anchor complement)
theorem checked : certificate = true := by decide
#print axioms checked
end A240712.Cert11
