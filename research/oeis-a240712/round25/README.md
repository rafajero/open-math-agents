# A240712, round 25 — overlapping anchors and the exact residual

H2 asks for a qualified prime partition of every 2n with n>300. H1 is proved. A qualified prime has a prime neighbour at distance 6 or 12. We checked the official brief/board, the OEIS entries, the upstream proof PR filenames and the fork's R2, R4, R15–R24 results. The open proof PRs found touched H1 only. The formal proofs reuse NearbyCover and Profiles. No new Mathlib dependency is required.

## 1–2. Which mixed witnesses can matter?

Let E* be the n>300 in E6 for which the gap-12 center route and both near-diagonal routes fail. R15 identifies the gap-6 center test with the three indices n−3,n,n+3, and gives 27 diagonal tests. R2 exact_cover makes being in E* equivalent, on the tail, to the absence of any same-gap representation. R2 Mixed is exactly the existence of prime lower pairs a,a+6 and b,b+12 with 2n=a+b+s and s in {0,6,12,18}. R17 gives a guarded finite count of these certificates.

Define Q6 as the primes with at least one gap-6 neighbour and no gap-12 neighbour. Define Q12 by exchanging the two distances. In E*, a mixed representation must have one summand in Q6 and the other in Q12. Indeed, sharing a distance would give a same-gap partition and contradict exact_cover. Conversely any such pair solves the original target, after ordering. Thus H2 is equivalent to M(n)>0 for every n in E*, where M(n) counts p in Q6 with 2n−p in Q12 and 2≤p≤2n−2. Each partition has a unique orientation in this count.

The general tail_pure theorem uses P with ¬P 0 in R2's pair-sum formulation. R15's as_sum/target_iff relate it to the ordered prime formulation; tail_pure is a reduction, not a proof of positivity.

## 3. Full masks versus scalar bounds

Use integer coordinates in units of six. Mark every left endpoint of the selected gap-6 anchors. On the right, position i represents the complement of left position i. The right universe is the union of radius-two neighbourhoods of the marked left positions. Put an edge between positions at distance 1 or 2 if at least one is a reflection of a marked left endpoint. A right prime on both ends certifies a representation. The right vertices count distinct integers, even where anchor windows overlap.

For separated supports, with the left mask consisting of the chosen endpoints, this graph has precisely the same pairs as all translated four-slot R19 tests on the same support (with zero extension). Every R19 win uses two right positions and a marked left summand. Conversely, a marked left summand i has a partner j at distance one; its right partner k lies at distance one or two from i. The three coordinates span at most three units and local_complete verifies that one R19 window detects the pair. This comparison already allows R20–R22 to use the full local win information. Imposing an identical arithmetic mask on both sides of the comparison preserves the equality. It makes no claim about additional primes outside the selected supports or rectangles cut by the separation boundary.

With two consecutive anchors the separate scalar bounds 4 per six-slot window permit 5 of the 7 positions. The joint graph allows 4. With three consecutive anchors the corresponding numbers are 6 and 4 of 8. These are improvements over scalar compression; the full earlier windows already imply them. check.py independently compares the edge sets and computes both capacities for all 5 two-anchor and 25 three-anchor connected shapes (successive base gaps from one to five units).

## A residue class and a restriction on the left anchors

Suppose a,a+6,a+12 are prime, a>5, 5 divides n, and y=2n−a−24≥a+12. In the seven right positions y+6j (0≤j≤6), either indices 0,5 or 1,6 are multiples of five. For the five remaining positions, the maximum number compatible with no successful edge is two. Three right primes suffice. The two-mark bound is sharp for Boolean masks. three_primes proves the transfer to the ordered Goal for any predicate satisfying the elementary prime restriction on proper multiples of 5.

Within E*, the endpoints a,a+12 have both types of neighbour. Only p=a+6 can be used, and a prime extending this triplet to either side disqualifies p as well. A four-prime block a,a+6,a+12,a+18 contributes no summand at all to a residual representation. For 5|n and q=2n−a−6>17 the triplet gives a sharper direct test: a is 1 or 2 modulo 5. In the first class q+12 is divisible by 5, so the two necessary right primes are q and q−12. In the second class they are q and q+12. With those two primes the witness is sufficient. The inequality q>17 avoids the prime-equals-divisor exception, and only the seven-slot criterion requires the separation hypothesis. Doublets can also yield witnesses. A doublet endpoint still has to pass the global Q6 test.

## 4. Arithmetic test and obstruction

For a chosen set of genuine Q6 endpoints p at fixed n, form directed candidates (p,e) with e=−12 or 12 and q=2n−p, q+e both at least 2. On the triplet branch above, keep just the forced direction. Remove candidates with a proper prime divisor ≤z of either right entry. Call the survivors D. A sufficient per-target inequality is

    |D| > sum over primes z < r ≤ sqrt(2n+12)
          of #{(p,e) in D : r is a proper divisor of q or q+e}.

Each failed candidate contributes at least once by its least prime factor. An individual r is charged only once per candidate, even if it divides both entries. Counting each failed candidate at its first divisor makes the debit exact. For n in E* any surviving prime pair automatically has its selected q in Q12. There is no uniform bound on this debit here.

A second obstruction concerns the size of the pool across a dyadic interval. If A contains all Q6 endpoints used anywhere on X≤n≤2X, the number of targets repaired through A is at most 2|A| times the number of prime pairs b,b+12 with b≤4X. Each p and such b permit at most two choices of n. The classical fixed-shift upper-bound sieve gives O(|A|X/log² X) (Green–Tao, Restriction theory of the Selberg sieve, equation (1.8), https://www.numdam.org/item/JTNB_2006__18_1_147_0/). Informal application only. Thus o(log² X) distinct endpoints across the whole interval cannot cover a positive fraction of its targets. The size of E* is unknown, so this does not rule out covering E* by a small family.

From 301 through 22000, the pure count vanishes at 41 targets, the last at 1588. All 21700 targets have a gap-6 center at one of the three indices. At 304, e.g., 608=31+577=37+571. An unconditional positive lower bound for M on this entire tail is therefore false. Counting target-level availability of the Q6 doublet and triplet routes gives 578 doublet only, 86 triplet only, 20995 both and 41 neither. We classify the summand as triplet if both its distance-six neighbours are prime. Independent trial-division and bitset sumsets reproduce these counts and the entire list of zero targets. The seven-slot three-prime test covers all 4340 multiples of five in this interval; it allows centers too. No member of E* was tested in this interval.

Next: use the implication M(n)=0 ⇒ a homogeneous center or diagonal exists, restricting the arithmetic estimate to simultaneous failures. Compare congruence losses of pure doublets and isolated triplets on those conditions. The 41 known misses supply positive controls for the fallback. The R24 square obstruction concerns a particular selector and does not assert E6 membership.

## Reproduce

Use the project pin Lean 4.33.1. Compile FixedGap then round2/NearbyCover to oleans; compile round19/Profiles to an olean. Add their directories to LEAN_PATH and run lean on Residual.lean and Overlap.lean. All twelve public lemmas were compiled and audited via #print axioms. Only propext, Classical.choice and Quot.sound occurred. The numeric computations are ordinary finite Python checks: python round25/check.py. The R24 addendum SelectorSquares.lean was also recompiled; square_obstruction uses propext and Quot.sound.
