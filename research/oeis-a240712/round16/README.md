# Round 16 · A240712 and the exceptional tail

H2 asks for a partition of every 2n, n>300, into two primes each having a prime neighbor at distance 6 or 12. H1 is recorded as proved in the official brief. We retain the exact E6 predicate and target equivalence from round 15. This round addresses plan items 1, 3, 2, 5.

## Weak centers in the finite search

Among 5≤m≤1,000,000 there are 42 missed gap-six centers. Their shifts by −3,0,3 affect 60 distinct tail indices within the search window. For each, fragile.csv gives the counts of separated witnesses for each nearby center, the gap-12 total, the number of diagonal rows and the number of mixed triples. The minimum gap-six sum is 3, attained only at 391 and 484, each with profile (2,0,1). Respectively 13 and 9 gap-12 witnesses and 24 and 22 mixed triples survive, with zero diagonal rows. The first mixed witnesses (lower gap-six endpoint, lower gap-twelve endpoint, shift index) are (151,631,0) and (61,907,0). All 60 have gap-12 and mixed coverage; 25 have diagonal coverage. These counts describe misses of individual centers, not elements of E6.

## Local restrictions on partitions

For each total T, missing a d-center means the set of smaller Goldbach summands at T contains no two elements differing by d (Nearby in round 2). Under failure of all six centers, the two exclusions apply together at T=2n, and separately at 2n±6 and 2n±12 respectively. When both diagonals also fail, opposite_types proves that any partition of 2n cannot have both summands qualified by the same gap. Every qualifying partition must therefore use one 6-only and one 12-only endpoint.

More sharply, fix a lower endpoint x of a gap-six prime pair and set z=2n−x−12 with x+6≤z. On E6, adjacent prime hits in z,z+6,z+12,z+18 are impossible: together with x,x+6 they give a separated 6-center at 2n−6,2n or 2n+6. Any two hits two slots apart give a mixed certificate. Explicitly, for hits z,z+12 the two rows are (x+6)+z=2n−6 and x+(z+12)=2n. For hits z+6,z+18 they are (x+6)+(z+6)=2n and x+(z+18)=2n+6. Thus simultaneous failure allows at most one hit or just the two extremes at every such anchor. four_slots formalizes the sufficient criterion. Existence of a suitable anchor on each exceptional index remains open.

## Every bounded catalogue can fail on the 541 progression

Write I(k)=98017920+232792560k. Given any anchor bound A and parameter cutoff K, take b=K+A+1, H=2I(b), L=H!. For all t≥0 use k=b+(1+t)L. For each a≤A the complement is (H−a)+465585120(1+t)L, strictly greater than and divisible by H−a>1. Hence every complement is composite simultaneously, infinitely often in this very progression. No assertion that these indices belong to E6 follows. blocked_catalogue proves this unconditionally.

## How many simultaneous failures can the moments exclude?

Let D be the indices X<n≤2X in the 1007 residue classes modulo 2310 with no diagonal (round 15). At each n let R count ordered pairs of lower endpoints of types (6,6), (12,12), (6,12) whose sum is respectively 2n minus a shift in {0,6,12}, {0,12,24}, {0,6,12,18}. Endpoint choice and the round 2 decomposition give R>0 exactly when the target is represented. On D its zeros are precisely the simultaneous failures. Write S1=sum R and S2=sum R². By Cauchy on the support, the number of failures is at most |D|−ceil(S1²/S2) if S2>0, otherwise |D|. Apply the bound separately to each residue and sum to improve it. The table gives exact finite computations.

| X | Targets | Bound pooled | Bound by residue | Exact failures |
|---:|---:|---:|---:|---:|
|500|227|34|0|0|
|5000|2181|295|0|0|
|50000|21801|2881|0|0|
|500000|217967|29265|4051|0|

A strict inequality |D| S2−S1² < S2 in a nonempty group with S2>0 suffices to eliminate every failure there. The finite support inequality itself is unconditional. Uniform estimates for the moments of the shifted prime-pair convolutions are missing. Even a saving of ηX for a fixed η>0 along unbounded dyadics would imply an unbounded supply of prime pairs of fixed difference 6 or 12: if M counts qualifying primes up to 4X, the number of represented targets is at most M(M+1)/2 by counting unordered summand pairs. In particular M≥(sqrt(1+8ηX)−1)/2. This last implication is informal. Next investigate lower bounds using anchors that vary with the target, concentrating on the two distance-12 alignments above.

## Verification and reproduction

Lean 4.33.1 compiled Residual.lean with round15/Exceptional.olean and its imports on LEAN_PATH. All four reported lemmas passed #print axioms with only propext, Quot.sound and (support_moment only) Classical.choice. No sorryAx or project axioms. Reused round2/NearbyCover.lean, round15/Exceptional.lean, Mathlib's factorial divisibility and finite-sum Cauchy inequality. The counts are finite computational checks outside Lean. Run python round16/fragile.py, then compile moments.cpp with g++ -O2 and pipe its binary output to a temporary file. Run python round16/dyadic.py FILE. The exact transforms use length 2^21 and modulus 998244353; each convolution coefficient is at most 10^6, so there is no modular wraparound. Four direct enumerations check the shift conventions. The official tail is open.
