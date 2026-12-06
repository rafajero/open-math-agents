# Round 14 — spacings, an 863-void, and genuine neighboring prime pairs

The desk lists R1.H2 (all n>300) open. We carry out all four proposals after round 13.

## Exact occurrence distances

An occurrence starts at x when all three specified edges (x+u,j) pass the old wheel. Distance is the difference of consecutive occurrence starts, including across the period boundary. The eight shapes below are ordered as in gaps.cpp. For each wheel scan all n modulo P/2 and starts modulo P; precompute the left-unit conditions at x and the right-unit conditions at 2n−x for each shape. No symmetry reduction is used. maxima.txt gives P, mode (0,1,2), the worst distance, a target and the preceding occurrence start. The next start is the last column plus the distance.

| Old primes through | Round-13 shape | With reflection | Eight shapes |
|---|---:|---:|---:|
|11|2310|1890|1026|
|13|25410|18390|5460|
|17|161700|68880|30030|

For the old wheel through 17, a single shape attains its worst spacing at n=103 between 105577 and 267277. With eight shapes the extremal example is n=18784 between 295417 and 325447. Thus the extra shapes reduce the maximum by 81.4% relative to the original shape. A width-91 pattern and an arbitrary protected triple somewhere in a much wider window have different spacing statistics; see round 13.

## Which shapes help?

Write a shape as three offsets followed by three branch indices. The individually universal shapes are (0,30,90;3,3,0) and its reflection (0,60,90;3,0,0). They exhaust the normalized width-at-most-91 triples that (i) can occur at every target for every old wheel and (ii) are immune to every single new prime q≥13. Three protected edges must have distinct offsets. For admissibility for all targets mod 2 and 3, the offsets must agree mod 2 and mod 3: e.g. for target 2n=1 mod 3 every anchor is forced to 2 mod 3. After normalization enumerate two different positive multiples of six up to 90 and all 64 branch assignments. For each small old prime check the target residues. Larger old primes exclude at most 12 start residues. For (ii), compare all same-side slot differences between distinct edges; any zero or divisor prime ≥13 disqualifies the shape. These tests give two shapes by exhaustive computation.

To shorten the remaining gaps, allow shapes restricted to some target residues. On the three worst intervals of the two-shape union we searched the same offset grid, retaining shapes realizable for some target at each small prime and immune to every single q≥13. On each interval select the shape minimizing the largest remaining subgap (ties: most new occurrences, then lexicographic order). The three choices, respectively, are (0,42,90;2,0,1), (0,24,60;0,1,0), (0,24,66;0,3,1). Add these and their reflections; the reflection sends (u,j) to (w−u,3−j), reordering the edges. The union still works for every target because it contains the original shape. We do not claim optimality among conditional shapes. All eight sets of cross-edge distances are independently reconstructed in audit.py. The Lean noCollision lemma checks that no new prime ≥13 divides any distance on the list.

## 840 positions can all fail

At n=130182463 and wheel 223092870 (through 23), every anchor x strictly between 110343193 and 110344057 fails in all four branches. The bounding anchors survive on branches 2 and 3, respectively. Thus there are 863 consecutive failures. The sharp uniform forcing length is at least 864, improving 840; the global optimum is still unknown. witness.py finds the example using round 12's residual-cover test on windows selected from round 11's spectra, lifts the parameters by CRT, then verifies the gcds.

## A240713 at the two extremal targets

For both n in witnesses.txt, and each d=6,12, we found witnesses at all of n−d/2,n,n+d/2. Each center m has primes x,x+d,y,y+d with x+d≤y and x+y+d=2m: its ordered nearby partitions are (x,y+d) and (x+d,y). At n=6639326 take d=6, x=83,y=13278563; at n=127885451 take d=6, x=3323,y=255767573. The direct centers provide actual decompositions at both targets, independent of the location of the mixed-gap sieve void. The 12 rows are local instances; the conjecture's open tail is unaltered.

## Reproduction

Run python3 shapes.py, build and run gaps.cpp as indicated in its header, and run python3 audit.py and python3 witness.py. The latter imports gcd and residue helpers from round12. The search and spacing maxima are finite computations. Compared with rounds 2 and 11–13, the current desk brief and Mathlib's Nat.Prime and norm_num support. Next: allow target-dependent shapes with offsets outside the multiple-of-six grid in target classes permitting them, and measure the gain where the eight-shape union still has gaps of length 30030.

Certificates.lean was compiled with the project pin Lean 4.33.1. The axiom audit covered noCollision, void863, endpoints and all twelve witness lemmas. Only standard axioms occur, and void863 and endpoints have none.
