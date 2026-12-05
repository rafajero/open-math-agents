# A240712 round 10. Transition to 19 and a one-prime stability theorem

The official brief still lists H2 (all n>300) open. We retain the sufficient mixed-gap test: for one j in {0,1,2,3}, x,x+6,y=2n−x−6j,y+12 must all be prime. The computations below test coprimality to a wheel. All lengths are counts of consecutive integers; a distance d between successive survivors means d−1 rejected positions.

## 1. Lift the extremal 17-gap

Let P=510510, T=P/2. For each h,k from 0 through 18 take n=9728+kT and translate the old endpoints 222143,222641 by hP. Search outward to the first new survivor on each side. The distribution of new bounding-survivor distances (distance: number of lifts) is 498:225, 504:75, 510:18, 516:1, 528:30, 534:5, 540:1, 558:4, 564:2. Thus at most 563 consecutive positions are rejected here. One maximizing lift is n=4349063 with endpoints 7369217 and 7369781. All four old extremal cases produce the same distribution: reflection extends directly, and for the special mod-3 translation from round 9 one may add old periods to the target and start so the new residues are preserved at 19.

## 2. Global optimum and a failure of the five-pair test

The new uniform free length is **780**. Thus every 780-block has a survivor and 779 positions can all fail. A positive example is n=6639326, rejected x=8152512 through 8153290; bounding survivors 8152511 (branch 0) and 8153291 (branch 2). The old wheel splits this new gap into distances 246,6,120,30,84,6,138,6,114,30. The old gap of 497 rejected positions plays no role here.

The uniform length guaranteeing a five-edge matching in the old candidates modulo 19 is **786**. At old n=20789 the window 485322..486106 has length 785, twelve branch pairs and maximum matching size four; every one of its 361 extensions still retains at least three branch pairs. Matching alone is sufficient but loses six positions at this cutoff.

scan.cpp checks every old target up to the two round-9 symmetries (85086 representatives). It partitions possible left bounding survivors into groups. A five-matching common to the interiors of all threshold-length gaps in a group prunes it; on failure exact augmenting paths and all feasible prescribed covers are tested. The value 564 used for pruning is already attained in step 1. A maximal gap can start immediately after an old survivor because a new survivor is also an old one. The same observation applies to maximal matching-free runs: if the predecessor has no old edge, it can be included for free. All lifts of an old interval are included: the two parameters of the forbidden pairs range independently mod 19 by CRT. A separate implementation, cover.cpp, uses only reflection, and computes the same global length via feasibility of the four lines selected by the first edge. It does not require the lower bound from step 1.

## 3. A general bound and an exact stabilization threshold

For a fixed old wheel P containing 6 and having sharp free length L, let D(P) be the least length such that **no** old window of that length has every old edge covered by the two prescribed pairs of *integer* coordinates. Write i=x−s for offsets in a B-block, v=i+6j. The cover condition is that every edge satisfies
a=i or a=i+6 or b=v or b=v+12.
Here b is the right cover parameter shifted by 12. Define the modular version by reducing these four candidate coordinates modulo the new prime q. Independently prescribed left and right parameters are realizable by varying the old-period lifts of the target and interval start, since q does not divide P.

For every new prime q≥5 one has D(P) ≤ L(Pq) ≤ L+4P: integer covers reduce modulo q (use a window of length D−1 for the lower bound). For the upper bound take any old survivor and a passing branch in the first L positions; five copies x+kP for k=0..4 still pass that branch at the old wheel. The new prime forbids at most four values of k modulo q.

**Stability theorem.** If q>D(P)+29 then L(Pq)=D(P). All four parameter values in a B-block are between 0 and B+29 inclusive. For q>B+29 the tests are identical with integer coordinates; apply this at B=D(P). Integer cover parameters outside the range may be discarded or replaced by unused residues; equivalently the nonempty sets of candidate values on either side are unchanged. Thus we get the exact large-prime value from the old wheel alone.

There is also an explicit estimate D(P) ≤ 3L+36. For an integer cover, all old surviving x must lie in two integer intervals of lengths 7 and 31: [a−6,a] and, with the shifted parameter convention for offsets, [b−30,b]. In a window of 3L+36 the complement has at most three components and at least 3L−2 positions. One component contains an L-block, which must have an old survivor. This contradicts the cover. In particular a single new prime q>3L+65 always gives length at most 3L+36. These estimates concern one prime adjoined to a fixed old wheel, not all primes through q.

| Old sieve through | Old L | D(P) | Next prime | Measured L(Pq) | Exact for any single prime q greater than |
|---:|---:|---:|---:|---:|---:|
|11|138|210|13|234|239|
|13|234|390|17|498|419|
|17|498|624|19|780|653|

Compute D(P) via cover.cpp with q=0. Given the first edge (u,v), any successful cover has a=u, a=u+6, b=v, or b=v−12 in the unshifted convention. Fix one of those four possibilities. The first edge missed on the fixed side allows at most two values on the other side; intersect with the possibilities from each further edge. This directly tests exact coverability both for integer and for modular coordinates. The search needs old starts only modulo P because the integer parameters may translate freely. The old sharp length is a lower bound for the integer problem: an empty old interval is coverable.

## Validation and reproduction

Build both C++ programs with g++ -std=c++20 -O3 -march=native -fopenmp. Run scan without arguments (an optional argument limits the target range for diagnostics). Run cover on (P,L,q)=(2310,138,0 or 13), (30030,234,0 or 17) and (510510,498,0 or 19). Run python3 lifts.py and python3 check.py inside round10. The global extrema and D-values are exhaustive finite computations. The arithmetic transfer from residue covers to sieve windows and the interval bound are given above as informal proofs.

Stability.lean formalizes local integer/modular cover equivalence when q>B+29 and verifies the 779-rejection example and both endpoints by kernel reduction. Compiled with cached Lean/Mathlib 4.8.0 ('ulimit -s 131072; lean -s 131072 round10/Stability.lean'); #print axioms yields only propext, Classical.choice and Quot.sound across all three theorems. Project toolchain 4.33.1 validation is pending. Consulted the official brief, OEIS A240712, prior rounds 6–9 and the Mathlib modular arithmetic lemmas used here. No claim of literature priority. The next task is to bound how much modular wraparound can extend an integer cover for the small next prime. At 19 it accounts for the difference 780−624=156. The square-root cutoff needed to deduce primality is still out of reach.
