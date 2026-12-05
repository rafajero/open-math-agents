# A240712 round 8: optimal intervals through 13 and a lifting criterion

The target remains A240712(n)>0 for every n>4. The project brief marks H2 (n>300) open. We study a sufficient mixed-gap configuration, not primality itself. Use j=0,1,2,3; y=2n−6j−x. A branch survives at z if x,x+6,y,y+12 are coprime to the product P of primes up to z. The triple uses branches 0,m,3 with m=2 when 2n mod 5 is 1 or 2 and m=1 otherwise. Free choice requires the same branch to survive all primes.

| z | One fixed base j=0 | Any base | Common triple |
|---|---:|---:|---:|
| 5 |30|18|30|
| 7 |150|48|210|
| 11 |420|138|1050|
| 13 |690|234|4620|

These are sharp worst-case block lengths over every n and starting position. At z=13 the period in x is 30030 and 15015 suffices for n. For the three columns, examples (n, last survivor before the gap) are (458,6137), (1468,26497), (164,11441). At these examples the next L−1 integers fail. Taking n in the same residue class arbitrarily far out gives examples on the open tail. In the free case choose the block [2,235]. For n≥128 all four forms are ≥2 since y≥256−18−235=3. This gives a positive modular witness which can still contain composites.

## Where the 233 rejected anchors come from

At n=1468 the last and next free survivors are 26497 (branches 0,3) and 26731 (1,3), with all values interpreted modulo the period. Between them exactly nine anchors, supporting twelve (x,j) pairs, formerly passed at z=11. Three anchors (26527,26533,26683) have x=0 or −6 mod 13 and lose every branch. The remaining six (26557,26563,26617,26623,26641,26707) lose each surviving branch because x+6j is 11 or 10 mod 13: these are 2n and 2n+12 mod 13. This describes one extremal gap; uniqueness is not asserted. Adding 15015 to n makes all four expressions positive throughout this particular example without changing the sieve.

## Transfer to a new prime

Represent each old surviving pair (x,j) by an edge from x mod q to (x+6j) mod q. Sieving by q discards exactly the edges incident to left residues {0,−6} or right residues {2n,2n+12}. Consequently **five edges with pairwise distinct left endpoints and pairwise distinct right endpoints suffice to preserve at least one candidate**. This holds for every prime q, every preceding finite sieve and every interval. The cardinality argument is formalized in Matching.lean; the correspondence with the four forms follows by reducing their displayed expressions modulo q. In particular it is valid simultaneously for translations preserving the old sieve: translating all x and translating n shifts endpoint residues but preserves injectivity. The matching condition is sufficient; smaller matchings can survive.

One consequence for an arbitrary old sieve with a uniform free block length L: sample five L-blocks separated by 18 skipped integers. Their L'=5L+72 consecutive positions guarantee five witnesses with distinct integer x and distinct x+6j, since consecutive blocks have closest possible anchors 19 apart. All left and right coordinates together span at most L'+17. For any single additional prime q>L'+17 the five are still distinct on each side mod q; hence L' works uniformly for that extension. For the wheel through 13 this gives L'=1242 for any one extra prime q>1259. It leaves smaller primes and the iteration to the square-root cutoff open. This corollary is an informal proof.

## Verification and sources

Run python3 round8/diagnose.py from the repository's problem directory (Python 3.10+). It reuses round7/verify.py to exhaust the full period and traces all nine anchors. The independent Lean certificate repeats p-bit words by multiplying by (2^P−1)/(2^p−1), intersects the six prime masks, rotates the complementary mask for each branch, and computes coverage by doubling, following round 7. A cyclic window is covered iff some bit in that window is set. Coverage and the three failures one below the proposed lengths are checked across the 91 batches of 165 residues. A second direct test uses gcds at all three extremal gaps. Small.lean verifies the z=5,7 cases; round7/Certificate.lean covers z=11. These finite statements certify Boolean computations, with the bit interpretation explained here and in round 7.

Consulted the official brief (including H2), OEIS A240712/A240713, earlier round files, and Mathlib finite-set cardinality and matching material. We make no priority claim for the elementary matching bound.

Next: identify the intervals at z=13 where no five-edge matching mod 17 exists, and test exact elimination by the two prescribed residue pairs on those intervals. The long-term obstacle is simultaneous primality with n varying.

Local validation: source the existing Lean/Mathlib 4.8.0 environment, set 'ulimit -s 262144', then run 'lean -j1 -s 262144 round8/Certificate.lean', 'lean round8/Small.lean' and 'lean round8/Matching.lean'. The batched upper bound and direct lower bound (Cert13.exhaustive and Cert13.sharpness) require only propext, as do the two smaller certificates. The matching lemma requires propext, Classical.choice and Quot.sound. No sorryAx or project-specific axiom; the 4.33.1 project toolchain remains untested.
