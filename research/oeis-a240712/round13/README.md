# Round 13 — lifting the 779 void; spacing of protected triples

The official R1.H2 statement is open. These are finite-wheel results for the sufficient mixed-gap sieve: an edge (x,j) passes when x,x+6,2n−x−6j and 2n−x−6j+12 are coprime to the wheel. Steps 1 and 3 from the plan were attempted.

## The extremal family through 23

For the round-10 void at n=6639326 with bounding anchors 8152511 and 8153291, take all 529 lifts modulo 23 of start and target (translations by hP and kP/2 for the old period P=9699690). The maximal void containing that translated interval has the following lengths and multiplicities: 779 (361), 785 (19), 791 (57), 797 (76), 803 (2), 809 (6), 821 (4), 839 (4). To keep all arguments positive one may raise n by a multiple of 223092870/2. At n=127885451 the 839 interior anchors of (105149351,105150191) all fail. Both endpoints survive. Thus the sharp global forcing length is at least 840; the exact maximum reported here is over these lifts only.

## How far apart are good window starts?

Fix d=D(P) from round 10. A good start is any start of a width-d window containing three old edges for which every choice of the two parameters at q misses an edge. The triple condition is exactly pairwise disjointness of the left residue sets and, separately, of the right residue sets: a shared residue covers two edges, leaving the opposite parameter for the third. Target reflection and translation orbits are those of rounds 9 and 11; these symmetries preserve disjointness, even when a reflection reverses the order of starts. The start of the window need not itself be an anchor.

| Old wheel | d | q | Max consecutive missing starts | Max distance G between good starts | Witness (old target, first missing start) | Target representatives with protected windows needing >3 edges |
|---|---:|---:|---:|---:|---|---:|
| 2310 |210|13|48|49|(1,1784)|26 / 386|
| 30030 |390|17|108|109|(4723,21944)|13 / 5006|
| 510510 |624|19|156|157|(2696,494862)|81 / 85086|

The program spacing.cpp groups starts by common cores, tests triples on all remaining distinct edge sets, and joins first and last missing runs across the period boundary. larger.csv lists the target representatives and counts of protected starts lacking a triple (552,216,2016 over the respective representatives). A direct gcd and combination scan also reproduced each extremal run and its two good neighbors. The triple criterion with d=B explains the sharp excess 108 and 156. It gives 48 at 13, compared with the true excess 24.

## A fixed triple for arbitrary finite wheels

Use offsets (0,3),(30,3),(90,0), giving a window of width 91. For a target t=2n the six left primality candidates are x+{0,6,30,36,90,96}; the six right candidates are t−x−{18,6,48,36,90,78}. There are at most 12 forbidden start residues at each old prime. At every prime p≥13 some start survives; at 2,3,5,7,11 the direct check works for every even target. CRT now produces such a start in every period for every old target. At any added prime q≥13 the three left slots {0,6},{30,36},{90,96} are pairwise disjoint modulo q, as are the three right slots {18,30},{48,60},{90,102}. Translating x preserves both facts. Thus this one pattern works simultaneously against any single new prime: the surviving edge may depend on the prime and its residue parameters.

An elementary quantitative spacing bound also follows. For squarefree P and fixed n let nu_p be the number of distinct forbidden start residues for this pattern and rho the product of 1−nu_p/p. For an interval of H starts, inclusion-exclusion and CRT give H*rho with absolute error at most K=product(1+nu_p)−1. Indeed each nonempty choice of primes contributes one progression per tuple of forbidden residues, each with counting error below one. Hence every G consecutive starts contain the pattern for G=min(P,floor(K/rho)+1). The trivial P bound follows from CRT. For B≥91, round 12 gives a vulnerable-run bound max(0,G+90−B). This controls spacing in terms of the wheel; it does not give a bound independent of its growth. The estimate may be very loose, and a sieve survivor need not be prime.

## Validation and next step

Run python3 lifts.py; compile spacing.cpp with g++ -std=c++20 -O3 -fopenmp and run it (stdout gives maxima, stderr gives the data rows for larger.csv). Pattern.lean compiles on project-pin Lean 4.33.1. patternCRT and disjoint_for_new_prime verify the modular existence and residue disjointness for the universal shape; void839 and endpoints verify the explicit 839 void. Axiom audit: only standard axioms; the latter two require none. The 529-family maximum and global spacing tables are finite computations. The inclusion-exclusion estimate is an informal proof. Prior art checked: round 5's finite-sieve CRT, rounds 10–12, the official brief, and Mathlib's CRT, ZMod and finset-cardinality lemmas. Next: measure gaps for this fixed width-91 pattern against alternate shapes to tighten the spacing estimate.
