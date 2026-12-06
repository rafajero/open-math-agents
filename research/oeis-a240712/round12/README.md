# Round 12 — endpoint certificates and joint prime covers

The desk still lists R1.H2 (all n>300) as open. Scope: planned steps 1 and 2. We study old sieve edges (x,j), j=0,1,2,3, and the prescribed two-parameter translates from rounds 10–11. Coprimality is a necessary condition for the mixed-gap construction apart from prime-equals-divisor cases; this computation is a wheel result only.

## Local certificates and a conditional spacing bound

In each row, positions are offsets from the position immediately before the void; each pair is (offset,branch). B is the base window length. The two triples lie in the first protected B-window to the left and right of the consecutive vulnerable starts, respectively. Each triple defeats all choices of the two old cover parameters modulo q. Any pair is coverable (round 11).

|q|old target|first vulnerable start|B|number of vulnerable starts|left triple|right triple|
|---|---:|---:|---:|---:|---|---|
|13|313|1088|210|24|(0,0),(30,0),(60,0)|(30,0),(60,0),(234,1)|
|17|4723|21944|390|108|(0,1),(54,3),(228,3)|(168,1),(228,3),(498,1)|
|19|2696|494862|624|156|(0,0),(246,3),(402,0)|(246,3),(402,0),(780,2)|

For any old target and new prime q, if every G consecutive positions contain the start of a protected d-window, d≤B, the longest vulnerable B-start run is at most max(0,G−1+d−B). Indeed a protected window starting at x in [s,s+G) lies in the B-window starting at max(s,x+d−B). Uniformity needs the same estimates across all old targets. The endpoint computation alone does not bound G on larger wheels.

Every finite noncoverable family admits an obstruction of at most 13 edges (informal). Start with any edge: one of four parameter equalities must hit it. Fix one equality and discard edges hit on that side. The choices on the other side must have empty intersection. Select one remaining edge; for each of its at most two residues select a remaining edge excluding it. These at most three edges refute the chosen equality. The initial edge and the four branch certificates suffice. This reduces certificate size, not its diameter or recurrence time.

## Two primes can cooperate

For distinct new primes q,r coprime to P, a window can be emptied iff some (a,b) mod q leaves a residual edge family coverable by a single pair (c,d) mod r. The Boolean forward and reverse directions are in Local.lean. Realizability uses the round-10 independent lifts together with CRT: if a0,b0 combine the left and right parameters modulo qr, translate start by hP and target by kP/2, taking hP=-a0 and kP=b0-2n-12+hP modulo qr. All four residue parameters are independent.

For P=510510, n=4447 and x=133027..133657 inclusive, there are exactly 12 edges. Neither 19 alone nor 23 alone admits any cover. Together they have 179 ordered parameter quadruples; one is (1,10) mod 19 and (1,0) mod 23. Its positive lift has n=122526847 and interval starting at 87940747. All 631 anchors fail the combined sieve by direct gcd verification. This does not decide the length-780 question.

## Reproduce and status

Run python3 round12/check.py from the repository's research/oeis-a240712 directory (uses round11/verify.py). Compile Local.lean with Lean 4.33.1. The abstract spacing and residual lemmas, six modular obstructions, example's edge list, separate immunity and joint cover are kernel checked. The three runs and 179 count are finite enumerations. The 13-edge bound and CRT construction above are informal. We also recompiled the unchanged round11/Subwindows.lean on the project pin 4.33.1. Both axiom audits returned only standard axioms; none contains sorryAx. Consulted the previous round files, the project's problem brief, OEIS and Mathlib's finite-set filtering definitions; the new file uses only Std. Next: estimate the spacing of compact obstructions across old targets or separately test whether length 780 survives two new primes.
