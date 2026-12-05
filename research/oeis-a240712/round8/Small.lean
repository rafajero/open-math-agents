import Lean

namespace A240712.SmallCert
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def full (period : Nat) : Nat := (1 <<< period) - 1
def mask (period : Nat) (ok : Nat → Bool) : Nat :=
  (List.range period).reverse.foldl (fun a x => (a <<< 1) + (if ok x then 1 else 0)) 0
def unit (period : Nat) (x : Nat) : Bool := Nat.gcd x period == 1
def anchor (period : Nat) := mask period (fun x  => unit period x && unit period (x+6))
def complement (period : Nat) := mask period (fun x  => unit period (period-x) && unit period (period-x+12))
def rotate (period : Nat) (a s : Nat) := ((a <<< s) &&& full period) ||| (a >>> (period-s))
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
def covers (period : Nat) (a k : Nat) := (cover (a ||| (a <<< period)) k 12 &&& full period) == full period
def check (period fixedLen freeLen tripleLen fixedN freeN tripleN base neg : Nat) (n : Nat) : Bool :=
  let branch := fun j => rotate period neg ((2*n+period-6*j)%period)
  let a := branch 0
  let b := branch 1
  let c := branch 2
  let d := branch 3
  let m := if [1,2].contains ((2*n)%5) then c else b
  let fixed := base &&& a
  let free := base &&& (a ||| b ||| c ||| d)
  let triple := fixed &&& m &&& d
  covers period fixed fixedLen && covers period free freeLen && covers period triple tripleLen &&
    (n != fixedN || !covers period fixed (fixedLen-1)) &&
    (n != freeN || !covers period free (freeLen-1)) &&
    (n != tripleN || !covers period triple (tripleLen-1))
def certificate (P a b c na nb nc : Nat) :=
  (List.range (P/2)).all (check P a b c na nb nc (anchor P) (complement P))
theorem atFive : certificate 30 30 18 30 8 1 1 = true := by decide
theorem atSeven : certificate 210 150 48 210 13 1 1 = true := by decide
#print axioms atFive
#print axioms atSeven
end A240712.SmallCert
