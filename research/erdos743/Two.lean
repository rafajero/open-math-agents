import Rank

/-!
Erdős 743 P4 supplement. Two centres, free versus prescribed triples.
Rafael Jerônimo de Lima e Silva (@rafajero), with Codex. Auxiliary only.
Uses Rank.lean at afac88737994a5e9805ffef6bbf36b7286101d01.

In the examples below there are four marked stars of edge lengths a to a+3
at two centres, all remaining colours paths. Begin with two stars at each
centre. At any vertex outside these two, a union of k rows, including s
stars, has degree at most min(s,2)+2(k-s). This still holds after any
sequence that keeps the centres inside the pair (they need not stay
at the same individual vertex). Allow one additional unit if the unique
fork is pruned differently. Four centre marks in two slots force deficit
at least two. The explicit marks show equality initially.

* a=5, n=17. Any triple touching two or more stars is trapped since
  the exterior bound is four. Any triple touching at most one leaves
  a colliding pair, so the residual deficit is at least one. Thus every
  improving triple must have drop parameter delta=1. There is such a
  triple, transposing the second centre with v in rows 5,12,13 by edge
  length. In particular no simultaneous exposed pair can be prescribed.
* a=6, n=19. Even a single selected star cannot escape in any triple.
* a=7, n=21. Even arbitrary fresh prunings cannot help a succession of
  trades on at most three rows each. The original nonstars are paths
  except one fork. Every pruning has maximum degree at most three there.

All bounds apply to arbitrary repartitions on the selected rows.
Each example reaches deficit one by a transposition on the indicated
rows. The certificate checks the packing and the witness after the
transposition. Tree interpretation and inference from the degree
inequality to nonexistence of a trade are written proofs.
-/
namespace E743.Two
open E743.Pin

theorem barrier {s k b d a : ℕ} (n : 0 < s) (m : s ≤ k)
    (deg : d ≤ min s 2 + 2*(k-s) + b)
    (bound : 2*k+b ≤ a ∨ (2 ≤ s ∧ 2*k+b ≤ a+1)) : d < a := by omega

def good (a k t : ℕ) (P : List Row) : Bool :=
  let m := 2*a+6
  let r := fun (z : Row) => z.2.2.1
  P.length == m-1 && (P.map r).eraseDups.length == m-3+t &&
    P.foldl (fun s e => s ||| mask e) 0 == 2^(m*(m-1)/2)-1 &&
    P.zipIdx.all fun (z,j) =>
      let i := j+1
      let p := z.2.1
      let v := r z
      p.length == i+1 && p.eraseDups.length == i+1 && p.all (· < m) &&
      z.1 == (a ≤ i && i ≤ a+3) && decide (v ∈ p) &&
      if z.1 then v == p.headD 0 &&
        (t != 0 || v == m-2+(if i%2 == a%2 then 1 else 0))
      else (v != p.headD 0 && v != p.getLast?.getD 0) == (i == m-3+k)

def check (a k v : ℕ) (D : List ℕ) (P : List Row) : Bool :=
  let f := E743.Cut.flip (2*a+5) v
  let Q := P.zipIdx.map fun (z,i) =>
    if i+1 ∈ D then (z.1,z.2.1.map f,f z.2.2.1,0) else z
  good a k 0 P && good a k 1 Q

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def rows51 : List Row := [
  (false, [3, 2], 3, 0),
  (false, [4, 3, 5], 4, 0),
  (false, [5, 4, 6, 3], 5, 0),
  (false, [6, 5, 7, 4, 8], 6, 0),
  (true, [15, 8, 9, 10, 11, 12], 15, 0),
  (true, [14, 0, 1, 2, 3, 4, 5], 14, 0),
  (true, [15, 2, 3, 4, 5, 6, 7, 13], 15, 0),
  (true, [14, 6, 7, 8, 9, 10, 11, 12, 13], 14, 0),
  (false, [8, 3, 9, 2, 10, 1, 11, 0, 12, 13], 13, 0),
  (false, [3, 7, 2, 8, 1, 9, 0, 10, 13, 11, 12], 12, 0),
  (false, [5, 2, 6, 1, 7, 0, 8, 13, 9, 12, 10, 11], 11, 0),
  (false, [2, 4, 1, 5, 0, 6, 13, 7, 12, 8, 11, 9, 10], 10, 0),
  (false, [2, 1, 3, 0, 4, 13, 5, 12, 6, 11, 7, 10, 8, 9], 2, 0),
  (false, [15, 1, 0, 2, 13, 3, 12, 4, 11, 5, 10, 6, 9, 7, 8], 1, 0),
  (false, [14, 15, 0, 13, 1, 12, 2, 11, 3, 10, 4, 9, 5, 8, 6, 7], 7, 0)
  ]

theorem trade51 : check 5 1 8 [5, 12, 13] rows51 = true := by decide +kernel

def rows52 : List Row := [
  (false, [3, 2], 3, 0),
  (false, [4, 3, 5], 4, 0),
  (false, [5, 4, 6, 3], 5, 0),
  (false, [6, 5, 7, 4, 8], 6, 0),
  (true, [15, 0, 3, 4, 5, 6], 15, 0),
  (true, [14, 15, 1, 2, 3, 4, 5], 14, 0),
  (true, [15, 2, 8, 9, 10, 11, 12, 13], 15, 0),
  (true, [14, 6, 7, 8, 9, 10, 11, 12, 13], 14, 0),
  (false, [8, 3, 9, 2, 10, 1, 11, 0, 12, 13], 13, 0),
  (false, [3, 7, 2, 8, 1, 9, 0, 10, 13, 11, 12], 12, 0),
  (false, [5, 2, 6, 1, 7, 0, 8, 13, 9, 12, 10, 11], 11, 0),
  (false, [2, 4, 1, 5, 0, 6, 13, 7, 12, 8, 11, 9, 10], 10, 0),
  (false, [2, 1, 3, 0, 4, 13, 5, 12, 6, 11, 7, 10, 8, 9], 2, 0),
  (false, [15, 1, 0, 2, 13, 3, 12, 4, 11, 5, 10, 6, 9, 7, 8], 8, 0),
  (false, [14, 0, 13, 1, 12, 2, 11, 3, 10, 4, 9, 5, 8, 6, 7, 15], 7, 0)
  ]

theorem trade52 : check 5 2 0 [5, 12, 13] rows52 = true := by decide +kernel

def rows61 : List Row := [
  (false, [7, 6], 7, 0),
  (false, [4, 3, 5], 4, 0),
  (false, [5, 4, 6, 3], 5, 0),
  (false, [6, 5, 7, 4, 8], 6, 0),
  (false, [3, 2, 4, 1, 5, 0], 3, 0),
  (true, [17, 3, 4, 9, 10, 13, 14], 17, 0),
  (true, [16, 0, 1, 2, 3, 4, 5, 6], 16, 0),
  (true, [17, 2, 5, 6, 7, 8, 11, 12, 15], 17, 0),
  (true, [16, 7, 8, 9, 10, 11, 12, 13, 14, 15], 16, 0),
  (false, [0, 6, 15, 7, 14, 8, 13, 9, 12, 10, 11], 11, 0),
  (false, [8, 3, 9, 2, 10, 1, 11, 0, 12, 15, 13, 14], 14, 0),
  (false, [3, 7, 2, 8, 1, 9, 0, 10, 15, 11, 14, 12, 13], 13, 0),
  (false, [5, 2, 6, 1, 7, 0, 8, 15, 9, 14, 10, 13, 11, 12], 12, 0),
  (false, [6, 8, 5, 9, 4, 10, 3, 11, 2, 12, 1, 13, 0, 14, 15], 15, 0),
  (false, [2, 1, 3, 0, 4, 15, 5, 14, 6, 13, 7, 12, 8, 11, 9, 10], 2, 0),
  (false, [17, 1, 0, 2, 15, 3, 14, 4, 13, 5, 12, 6, 11, 7, 10, 8, 9], 1, 0),
  (false, [16, 17, 0, 15, 1, 14, 2, 13, 3, 12, 4, 11, 5, 10, 6, 9, 7, 8], 8, 0)
  ]

theorem trade61 : check 6 1 10 [6, 13, 14, 15] rows61 = true := by decide +kernel

def rows62 : List Row := [
  (false, [7, 6], 7, 0),
  (false, [4, 3, 5], 4, 0),
  (false, [5, 4, 6, 3], 5, 0),
  (false, [6, 5, 7, 4, 8], 6, 0),
  (false, [3, 2, 4, 1, 5, 0], 3, 0),
  (true, [17, 0, 3, 4, 5, 13, 14], 17, 0),
  (true, [16, 17, 1, 2, 3, 4, 5, 6], 16, 0),
  (true, [17, 2, 6, 7, 9, 10, 11, 12, 15], 17, 0),
  (true, [16, 7, 8, 9, 10, 11, 12, 13, 14, 15], 16, 0),
  (false, [0, 6, 15, 7, 14, 8, 13, 9, 12, 10, 11], 11, 0),
  (false, [8, 3, 9, 2, 10, 1, 11, 0, 12, 15, 13, 14], 14, 0),
  (false, [3, 7, 2, 8, 1, 9, 0, 10, 15, 11, 14, 12, 13], 13, 0),
  (false, [5, 2, 6, 1, 7, 0, 8, 15, 9, 14, 10, 13, 11, 12], 12, 0),
  (false, [6, 8, 5, 9, 4, 10, 3, 11, 2, 12, 1, 13, 0, 14, 15], 15, 0),
  (false, [2, 1, 3, 0, 4, 15, 5, 14, 6, 13, 7, 12, 8, 11, 9, 10], 2, 0),
  (false, [17, 1, 0, 2, 15, 3, 14, 4, 13, 5, 12, 6, 11, 7, 10, 8, 9], 9, 0),
  (false, [16, 0, 15, 1, 14, 2, 13, 3, 12, 4, 11, 5, 10, 6, 9, 7, 8, 17], 8, 0)
  ]

theorem trade62 : check 6 2 0 [5, 6, 14, 15] rows62 = true := by decide +kernel

def rows71 : List Row := [
  (false, [3, 2], 3, 0),
  (false, [4, 3, 5], 4, 0),
  (false, [5, 4, 6, 3], 5, 0),
  (false, [6, 5, 7, 4, 8], 6, 0),
  (false, [7, 6, 8, 5, 9, 4], 7, 0),
  (false, [8, 7, 9, 6, 10, 5, 11], 8, 0),
  (true, [19, 10, 11, 12, 13, 14, 15, 16], 19, 0),
  (true, [18, 0, 1, 2, 3, 4, 5, 6, 7], 18, 0),
  (true, [19, 2, 3, 4, 5, 6, 7, 8, 9, 17], 19, 0),
  (true, [18, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], 18, 0),
  (false, [11, 4, 12, 3, 13, 2, 14, 1, 15, 0, 16, 17], 17, 0),
  (false, [4, 10, 3, 11, 2, 12, 1, 13, 0, 14, 17, 15, 16], 16, 0),
  (false, [8, 3, 9, 2, 10, 1, 11, 0, 12, 17, 13, 16, 14, 15], 15, 0),
  (false, [3, 7, 2, 8, 1, 9, 0, 10, 17, 11, 16, 12, 15, 13, 14], 14, 0),
  (false, [5, 2, 6, 1, 7, 0, 8, 17, 9, 16, 10, 15, 11, 14, 12, 13], 13, 0),
  (false, [2, 4, 1, 5, 0, 6, 17, 7, 16, 8, 15, 9, 14, 10, 13, 11, 12], 12, 0),
  (false, [2, 1, 3, 0, 4, 17, 5, 16, 6, 15, 7, 14, 8, 13, 9, 12, 10, 11], 2, 0),
  (false, [19, 1, 0, 2, 17, 3, 16, 4, 15, 5, 14, 6, 13, 7, 12, 8, 11, 9, 10], 1, 0),
  (false, [18, 19, 0, 17, 1, 16, 2, 15, 3, 14, 4, 13, 5, 12, 6, 11, 7, 10, 8, 9], 9, 0)
  ]

theorem trade71 : check 7 1 10 [7, 15, 16, 17] rows71 = true := by decide +kernel

def rows72 : List Row := [
  (false, [3, 2], 3, 0),
  (false, [4, 3, 5], 4, 0),
  (false, [5, 4, 6, 3], 5, 0),
  (false, [6, 5, 7, 4, 8], 6, 0),
  (false, [7, 6, 8, 5, 9, 4], 7, 0),
  (false, [8, 7, 9, 6, 10, 5, 11], 8, 0),
  (true, [19, 0, 3, 4, 5, 6, 7, 8], 19, 0),
  (true, [18, 19, 1, 2, 3, 4, 5, 6, 7], 18, 0),
  (true, [19, 2, 10, 11, 12, 13, 14, 15, 16, 17], 19, 0),
  (true, [18, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], 18, 0),
  (false, [11, 4, 12, 3, 13, 2, 14, 1, 15, 0, 16, 17], 17, 0),
  (false, [4, 10, 3, 11, 2, 12, 1, 13, 0, 14, 17, 15, 16], 16, 0),
  (false, [8, 3, 9, 2, 10, 1, 11, 0, 12, 17, 13, 16, 14, 15], 15, 0),
  (false, [3, 7, 2, 8, 1, 9, 0, 10, 17, 11, 16, 12, 15, 13, 14], 14, 0),
  (false, [5, 2, 6, 1, 7, 0, 8, 17, 9, 16, 10, 15, 11, 14, 12, 13], 13, 0),
  (false, [2, 4, 1, 5, 0, 6, 17, 7, 16, 8, 15, 9, 14, 10, 13, 11, 12], 12, 0),
  (false, [2, 1, 3, 0, 4, 17, 5, 16, 6, 15, 7, 14, 8, 13, 9, 12, 10, 11], 2, 0),
  (false, [19, 1, 0, 2, 17, 3, 16, 4, 15, 5, 14, 6, 13, 7, 12, 8, 11, 9, 10], 10, 0),
  (false, [18, 0, 17, 1, 16, 2, 15, 3, 14, 4, 13, 5, 12, 6, 11, 7, 10, 8, 9, 19], 9, 0)
  ]

theorem trade72 : check 7 2 0 [7, 15, 16, 17] rows72 = true := by decide +kernel

end E743.Two
