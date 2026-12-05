import Lean

namespace A240712.Cert13
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def period := 30030
def full := (1 <<< period) - 1
def unit (x : Nat) : Bool := Nat.gcd x period == 1
/-- Repeat a p-bit word across a full period. The multiplier is
1 + 2^p + ... + 2^(period-p) for each prime used below. -/
def periodicMask (p : Nat) (ok : Nat → Bool) :=
  let word := (List.range p).foldl (fun a r => if ok r then a + 2^r else a) 0
  word * (full / (2^p-1))
def primes := [2,3,5,7,11,13]
def anchor := primes.foldl (fun a p => a &&& periodicMask p
  (fun r => r != 0 && (r+6)%p != 0)) full
def complement := primes.foldl (fun a p => a &&& periodicMask p
  (fun r => r != 0 && r != 12%p)) full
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
def covers (a k : Nat) := (cover (a ||| (a <<< period)) k 16 &&& full) == full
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
  covers fixed 690 && covers free 234 && covers triple 4620 &&
    (n != 458 || !covers fixed 689) &&
    (n != 1468 || !covers free 233) &&
    (n != 164 || !covers triple 4619)

def block (b : Nat) := (List.range 165).all (fun i => check anchor complement (165*b+i))
-- 91 * 165 = 15015, the full period in n.
def checkedBlocks : Nat → Bool
  | 0 => true
  | b+1 => checkedBlocks b && block b
private theorem step (b : Nat) (h : checkedBlocks b = true) (k : block b = true) :
    checkedBlocks (b+1) = true := by simp [checkedBlocks,h,k]
private theorem batch0 : checkedBlocks 0 = true := rfl
private theorem batch1 : checkedBlocks 1 = true := step 0 batch0 (by decide)
private theorem batch2 : checkedBlocks 2 = true := step 1 batch1 (by decide)
private theorem batch3 : checkedBlocks 3 = true := step 2 batch2 (by decide)
private theorem batch4 : checkedBlocks 4 = true := step 3 batch3 (by decide)
private theorem batch5 : checkedBlocks 5 = true := step 4 batch4 (by decide)
private theorem batch6 : checkedBlocks 6 = true := step 5 batch5 (by decide)
private theorem batch7 : checkedBlocks 7 = true := step 6 batch6 (by decide)
private theorem batch8 : checkedBlocks 8 = true := step 7 batch7 (by decide)
private theorem batch9 : checkedBlocks 9 = true := step 8 batch8 (by decide)
private theorem batch10 : checkedBlocks 10 = true := step 9 batch9 (by decide)
private theorem batch11 : checkedBlocks 11 = true := step 10 batch10 (by decide)
private theorem batch12 : checkedBlocks 12 = true := step 11 batch11 (by decide)
private theorem batch13 : checkedBlocks 13 = true := step 12 batch12 (by decide)
private theorem batch14 : checkedBlocks 14 = true := step 13 batch13 (by decide)
private theorem batch15 : checkedBlocks 15 = true := step 14 batch14 (by decide)
private theorem batch16 : checkedBlocks 16 = true := step 15 batch15 (by decide)
private theorem batch17 : checkedBlocks 17 = true := step 16 batch16 (by decide)
private theorem batch18 : checkedBlocks 18 = true := step 17 batch17 (by decide)
private theorem batch19 : checkedBlocks 19 = true := step 18 batch18 (by decide)
private theorem batch20 : checkedBlocks 20 = true := step 19 batch19 (by decide)
private theorem batch21 : checkedBlocks 21 = true := step 20 batch20 (by decide)
private theorem batch22 : checkedBlocks 22 = true := step 21 batch21 (by decide)
private theorem batch23 : checkedBlocks 23 = true := step 22 batch22 (by decide)
private theorem batch24 : checkedBlocks 24 = true := step 23 batch23 (by decide)
private theorem batch25 : checkedBlocks 25 = true := step 24 batch24 (by decide)
private theorem batch26 : checkedBlocks 26 = true := step 25 batch25 (by decide)
private theorem batch27 : checkedBlocks 27 = true := step 26 batch26 (by decide)
private theorem batch28 : checkedBlocks 28 = true := step 27 batch27 (by decide)
private theorem batch29 : checkedBlocks 29 = true := step 28 batch28 (by decide)
private theorem batch30 : checkedBlocks 30 = true := step 29 batch29 (by decide)
private theorem batch31 : checkedBlocks 31 = true := step 30 batch30 (by decide)
private theorem batch32 : checkedBlocks 32 = true := step 31 batch31 (by decide)
private theorem batch33 : checkedBlocks 33 = true := step 32 batch32 (by decide)
private theorem batch34 : checkedBlocks 34 = true := step 33 batch33 (by decide)
private theorem batch35 : checkedBlocks 35 = true := step 34 batch34 (by decide)
private theorem batch36 : checkedBlocks 36 = true := step 35 batch35 (by decide)
private theorem batch37 : checkedBlocks 37 = true := step 36 batch36 (by decide)
private theorem batch38 : checkedBlocks 38 = true := step 37 batch37 (by decide)
private theorem batch39 : checkedBlocks 39 = true := step 38 batch38 (by decide)
private theorem batch40 : checkedBlocks 40 = true := step 39 batch39 (by decide)
private theorem batch41 : checkedBlocks 41 = true := step 40 batch40 (by decide)
private theorem batch42 : checkedBlocks 42 = true := step 41 batch41 (by decide)
private theorem batch43 : checkedBlocks 43 = true := step 42 batch42 (by decide)
private theorem batch44 : checkedBlocks 44 = true := step 43 batch43 (by decide)
private theorem batch45 : checkedBlocks 45 = true := step 44 batch44 (by decide)
private theorem batch46 : checkedBlocks 46 = true := step 45 batch45 (by decide)
private theorem batch47 : checkedBlocks 47 = true := step 46 batch46 (by decide)
private theorem batch48 : checkedBlocks 48 = true := step 47 batch47 (by decide)
private theorem batch49 : checkedBlocks 49 = true := step 48 batch48 (by decide)
private theorem batch50 : checkedBlocks 50 = true := step 49 batch49 (by decide)
private theorem batch51 : checkedBlocks 51 = true := step 50 batch50 (by decide)
private theorem batch52 : checkedBlocks 52 = true := step 51 batch51 (by decide)
private theorem batch53 : checkedBlocks 53 = true := step 52 batch52 (by decide)
private theorem batch54 : checkedBlocks 54 = true := step 53 batch53 (by decide)
private theorem batch55 : checkedBlocks 55 = true := step 54 batch54 (by decide)
private theorem batch56 : checkedBlocks 56 = true := step 55 batch55 (by decide)
private theorem batch57 : checkedBlocks 57 = true := step 56 batch56 (by decide)
private theorem batch58 : checkedBlocks 58 = true := step 57 batch57 (by decide)
private theorem batch59 : checkedBlocks 59 = true := step 58 batch58 (by decide)
private theorem batch60 : checkedBlocks 60 = true := step 59 batch59 (by decide)
private theorem batch61 : checkedBlocks 61 = true := step 60 batch60 (by decide)
private theorem batch62 : checkedBlocks 62 = true := step 61 batch61 (by decide)
private theorem batch63 : checkedBlocks 63 = true := step 62 batch62 (by decide)
private theorem batch64 : checkedBlocks 64 = true := step 63 batch63 (by decide)
private theorem batch65 : checkedBlocks 65 = true := step 64 batch64 (by decide)
private theorem batch66 : checkedBlocks 66 = true := step 65 batch65 (by decide)
private theorem batch67 : checkedBlocks 67 = true := step 66 batch66 (by decide)
private theorem batch68 : checkedBlocks 68 = true := step 67 batch67 (by decide)
private theorem batch69 : checkedBlocks 69 = true := step 68 batch68 (by decide)
private theorem batch70 : checkedBlocks 70 = true := step 69 batch69 (by decide)
private theorem batch71 : checkedBlocks 71 = true := step 70 batch70 (by decide)
private theorem batch72 : checkedBlocks 72 = true := step 71 batch71 (by decide)
private theorem batch73 : checkedBlocks 73 = true := step 72 batch72 (by decide)
private theorem batch74 : checkedBlocks 74 = true := step 73 batch73 (by decide)
private theorem batch75 : checkedBlocks 75 = true := step 74 batch74 (by decide)
private theorem batch76 : checkedBlocks 76 = true := step 75 batch75 (by decide)
private theorem batch77 : checkedBlocks 77 = true := step 76 batch76 (by decide)
private theorem batch78 : checkedBlocks 78 = true := step 77 batch77 (by decide)
private theorem batch79 : checkedBlocks 79 = true := step 78 batch78 (by decide)
private theorem batch80 : checkedBlocks 80 = true := step 79 batch79 (by decide)
private theorem batch81 : checkedBlocks 81 = true := step 80 batch80 (by decide)
private theorem batch82 : checkedBlocks 82 = true := step 81 batch81 (by decide)
private theorem batch83 : checkedBlocks 83 = true := step 82 batch82 (by decide)
private theorem batch84 : checkedBlocks 84 = true := step 83 batch83 (by decide)
private theorem batch85 : checkedBlocks 85 = true := step 84 batch84 (by decide)
private theorem batch86 : checkedBlocks 86 = true := step 85 batch85 (by decide)
private theorem batch87 : checkedBlocks 87 = true := step 86 batch86 (by decide)
private theorem batch88 : checkedBlocks 88 = true := step 87 batch87 (by decide)
private theorem batch89 : checkedBlocks 89 = true := step 88 batch88 (by decide)
private theorem batch90 : checkedBlocks 90 = true := step 89 batch89 (by decide)
private theorem batch91 : checkedBlocks 91 = true := step 90 batch90 (by decide)
theorem exhaustive : checkedBlocks 91 = true := batch91
#print axioms exhaustive

/-- Explicit bad blocks, checked from divisibility without the bit representation. -/
def passes (n x j : Nat) :=
  let y := 2*n + 2*period - 6*j - x
  unit x && unit (x+6) && unit y && unit (y+12)
def gaps :=
  (List.range 689).all (fun i => !(passes 458 (6138+i) 0)) &&
  (List.range 233).all (fun i => !([0,1,2,3].any (passes 1468 (26498+i)))) &&
  (List.range 4619).all (fun i => !([0,1,3].all (passes 164 (11442+i))))
theorem sharpness : gaps = true := by decide
#print axioms sharpness
end A240712.Cert13
