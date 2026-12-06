# A240712 round 18 · Joint Goldbach rows

The original H2 asks for a representation of every 2n, n>300, as the sum of two primes each having a prime neighbor at distance 6 or 12. The official brief marks H1 proved and H2 open. We use the exact round 15 decomposition. E6 means all three gap-six centers are missing. Six absences across five totals are a stronger hypothesis than E6. A center forces the original goal; there may also be diagonal or mixed repairs.

## 1. Exact screened capacity

Write down, in increasing order, the L possible smaller summands spaced by six. Mark a slot admissible if neither it nor its complement has a divisor from {2,3,5,7,11} smaller than the number itself, and both numbers are at least two. A partition must be in a marked slot. In the absence of both centers, occupied slots have index spacing at least three. On any Boolean admissibility mask, taking the earliest true slot and skipping the next two gives the exact maximum possible number of hits. Greedy.lean proves optimality against every legal packing and attainment on every finite mask. The key inequality is that removing two slots reduces capacity by at most one. For the single-gap test at neighboring totals, forbidden spacing one uses a one-slot skip, and forbidden spacing two splits into two independent parity chains. These single-gap variants are used computationally.

## 2. Two weak centers

windows.csv gives all ten smallest window lengths showing a strict improvement (all starts p≥2, p+6(L−1)≤m for total 2m, first start on ties). A gain requires actual count > screened capacity but ≤ unscreened capacity. At both central totals the minimum length is four. At 782 the partitions are 31+751 and 43+739 in the window starting at 25. At 968 they are 199+769 and 211+757 in the window starting at 193. The common gap is 12. Both windows contain two real hits, screened maximum one, old maximum two. For each of the eight neighboring total/gap tests the minimum length is three. When only gap 12 is relevant the old maximum used in the comparison is the exact unscreened single-gap maximum.

## 3. A joint 7-versus-10 obstruction

Use two lists x+6i, y+6j (0≤i,j<4), x+18≤y, with T=x+y+18. Count cross-list prime pairs on each of the five diagonals i+j=1,2,3,4,5. These have totals T−12,T−6,T,T+6,T+12. The forbidden row-index differences are respectively {2},{1},{1,2},{1},{2}. The sum of five independent maxima is 10. With two shared four-bit masks of endpoint primality, all six absences imply a sharp upper bound of 7, as certified over all 256 mask pairs. Masks 11 and 11 attain 7 in the Boolean model. Sharpness here concerns the abstract masks. The Lean theorem rectangle_forces transfers eight genuine row hits to a center at the target, given sound partitions for the counted rows; primality masks and the separation inequality give the premise. cross_rows is a simpler two-row version of the coupling. This does not give an eight-hit rectangle for arbitrary n.

Both weak targets actually beat the joint bound: bases (25,739) give counts (1,1,2,2,2) at n=391; (223,727) give (2,2,2,1,1) at n=484. These counts pass each individual row's numerical bound of two. The joint test can thus certify a center from row totals alone in cases where the five independent numerical bounds do not.

## 4. All four mixed branches, including boundaries

Set w=2n−x−18 in the integers for a lower gap-six base x. At positions i=0,...,5 mark primality of w+6i (values below 2 are false). A pair of hits at i and i+2 gives branch j=3−i, for i=0,...,3. Conversely every mixed witness at this x gives exactly such a pair for its j. This combines round 17's exact mixed_slots with the shift identity. Six_slots in Coupling.lean proves the forward rule for w natural; boundary handling with signed w uses the guarded experiment and the previous exact Hit definition. There are 25 masks avoiding all four mixed pairs: each parity chain of three admits five independent subsets. When x+6≤w and E6 holds, adjacent hits starting at i=1,2,3 are forbidden too; 20 masks remain. The middle adjacent restriction also holds separately whenever x+6≤w+6i. The 20 need not be realized by primes.

coupling.py also gives an exact per-target test on the Boolean model with all six centers absent: form the smallest possible prime support from the required anchor and marked slots. Reject impossible positions, inconsistent overlapping bits, any of the four mixed pairs at x, or a forbidden partition difference on any of the five totals. Additional primes cannot erase an existing center. Conversely if the minimal support passes, it realizes that Boolean mask. This classifies which masks are logically excluded by these local constraints alone, including overlaps, reversed positions and negative w. Actual primality can rule out additional masks. At (n,x)=(392,383), w=x, exactly masks 3,19,35,51 pass. At (379,751), w=−11, only 0,8,16,32,48 pass.

## 5. Where the second-moment bound loses 4051

Use round 16's exact shifted convolution weights and its rounded finite Cauchy bound per group. At 500000<n≤1000000, 984 classes contribute four apiece, 23 contribute five. Thus 4051 is diffuse across all 1007 classes. Refining modulo 2310·13 gives zero, with 13091 groups of size 16 or 17. On the disjoint interval 250000<n≤500000 the old bound is 2013 and the same refinement gives zero (sizes 8 or 9). As a control, splitting each old class into 13 consecutive groups of comparable sizes also gives zero in both intervals. These results give no evidence of a special role of 13 and use exact computed moments, not uniform prime-distribution estimates. The program produces the full per-class ranking in moments.csv.

## 6. Pairs of missed centers

Among 5≤m≤1000000 the complete starting indices of pairs of missed gap-six centers at distance three are 5,6,7,16,31,76. At distance six the only start is 10. No tail index 300<n≤1000000 misses two of the three centers n−3,n,n+3. For the small targets with all three centers in the search domain and at least two misses (8,9,10,13,16,19,31,34,76,79), the third center succeeds and a mixed repair exists in each case. This is a finite correlation statement. No general implication from two absences to the third center or a mixed witness has been proved.

## 7. Logarithmic obstruction, now formal

Let I(b)=98017920+232792560b, H=2I(b), P=lcm{H−a:0≤a≤H−2}, and n=I(b+P). The previous lcm_block shows that if p+q=2n with q prime then H≤p+1. In particular the statement applies to the smaller summand of any ordered prime partition. Since P divides Nat.lcmUpto H and H also divides it, n≤232792561·lcmUpto H. Mathlib's Chebyshev.psi_eq_log_lcmUpto and psi_le_const_mul_self now give in Lean

    log(n/232792561)/(log 4+4) − 1 ≤ p.

unbounded proves that n can exceed any specified cutoff. Neither membership in E6 nor existence of a partition on that subsequence is assumed as a theorem. The stronger liminf mentioned in round 17 is not part of this formalization.

## Verification

Compiled Greedy.lean, Coupling.lean, Rectangle.lean and LogBound.lean with project Lean 4.33.1. Compile round17/Shared.lean as Shared.olean first with round15/Exceptional.olean and its imports on LEAN_PATH. We reused the existing Lean environment and fetched the targeted Chebyshev dependency cache. All ten listed theorems were audited with #print axioms; no sorryAx or project-specific axioms. For the computations run python round18/coupling.py and python round18/check.py /path/to/weights16.bin (generate the latter with round16/moments.cpp). Consulted the current desk brief, OEIS A240712/A240713, prior rounds 2, 5, 15–17 and Mathlib's Chebyshev and finite-packing ingredients. Next quantify, on an independent range, how often all admissible rectangles fail to reach eight; a universal argument must either force occupancy or handle the remaining targets by a different repair.
