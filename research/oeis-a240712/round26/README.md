# A240712 R26 — simultaneous failure and overlap of divisor events

The target is a qualified prime partition of every 2n, n>4; H1 is proved and the official H2 for n>300 is open. We checked the official brief and board, OEIS A240712/A240713 and upstream open PR filenames (only H1 among those found). We reused R2, R15–R18 and R23–R25. E* and the exclusive gap classes Q6,Q12 are as in round25/Residual.lean. A six-center here is a separated pair of Goldbach partitions whose smaller summands differ by six.

## 1. The 41 zeros

Reconstructed all R25 pure-count zeros in 301..22000. For each zero take the nearest positive pure-count index on either side in the same residue class modulo five, restricted to that interval. This gives 81 matched observations and 76 distinct controls, with one lower control unavailable. For each index list the prime supports of the two partitions at each of n−3,n,n+3 and count each distinct support once in their union. centers.csv gives the three counts and the union, keyed by zero and control. supports.csv gives every pair of partitions for the 117 distinct indices. Relative to the mean of its own controls, 28 zeros have fewer supports, 13 have more, none ties, and the median paired difference is −4.5. The minima at n=316 and 346 both have six supports, with profiles (2,2,2) and (4,1,1). This is descriptive; all of these indices already have centers.

## 2. Isolation and a bounded family

Suppose p is in Q6 and q=2n−p is prime. A prime neighbour of q at distance 6 forces a homogeneous center or near diagonal (same_six). A neighbour at distance 12 gives Mixed. Thus E* plus failure of Mixed forces all four neighbours to be nonprime (isolated). Natural subtraction is guarded by P 0 false; only entries at least two are called composite.

One prime r>3 can divide at most one of q−12,q−6,q+6,q+12, since their nonzero differences are 6,12,18,24. one_slot proves this for r>3 coprime to 6. If three of these entries survive a cutoff and only two potential prime divisors above it remain, at least one entry is prime. Uniform sufficient family: p in Q6, q prime, q>29, q+12<841, and at least three of the four neighbours free of divisors 2..17. Any composite among those three would need 19 or 23; each kills at most one. This proves the target on the family, including its intersection with E*, without asserting that the intersection is nonempty. In general one can use the square of the third prime above the cutoff as the strict upper bound on q+12. At cutoff 17 there are 30 possible central primes q. If E* also holds, no q±6 can be prime. Only q=431 survives this extra restriction; 419 and 443 are both prime. The Lean finite classification unique_431 uses trial division up to 28 in the stated range; bounded_cover uses the square-root trial-divisor definition. This auxiliary statement has not been submitted as the OEIS main theorem.

## 3. Large factors on the same R25 candidate set

Take the first K true Q6 endpoints in increasing order subject to p≤2n−2. Each directed candidate (p,e), e=−12 or +12, has q=2n−p and q+e≥2. Retain it if neither entry has a proper prime divisor ≤17. For a larger prime r≤sqrt(2n+12), E_r is the set of retained candidates with p=2n or 2n+e modulo r, with the corresponding entry strictly greater than r. Enumeration uses congruences on p and left endpoint data. Right primality is checked separately for the exact benchmark. A surviving pair gives a qualified partition (mixed, possibly also homogeneous). It need not count as an exclusive pair outside E*.

The old upper bound on losses is the sum of |E_r|. For a forest F on event primes subtract the sum of |E_r intersect E_s| over its edges. For a candidate in k>0 events the induced forest on these k vertices has at most k−1 edges, hence still charges it at least once. A maximum-weight forest gives the strongest such correction. A further option is to charge E_h exactly and apply a forest on the remaining candidates, for each possible pivot h. This is the classical Hunter union bound applied to the R25 inventory, plus conditioning on one event; we claim the application and numerical comparison. See D. Hunter, An upper bound for the probability of a union, (https://www.cambridge.org/core/journals/journal-of-applied-probability/article/an-upper-bound-for-the-probability-of-a-union/092D711504BA968EF0D1D903A2685D60). Forest.lean proves validity for a parent-before-child numbering, and for the pivot split. These finite counts use divisor tests through the square root; this supplies no asymptotic saving without an independent estimate of the intersection weights and total debit.

Example n=335, K=16. Three directed candidates survive cutoff 17. Their event rows are {19}, {19,23}, and the empty set. The raw lower bound is zero. Subtracting the repeated charge yields one. The witness 670=311+359 has neighbours 317 and 347. This index is an exclusive-count zero: 359 also has a gap-six neighbour.

K=32, identical candidates in each column:

|group|targets|raw|forest|forest with pivot option|exact mixed|
|---|---:|---:|---:|---:|---:|
|R25 zeros|41|33|40|40|40|
|distinct controls|76|73|76|76|76|
|21001..22000|1000|309|908|910|910|
|22001..23000, fresh|1000|354|926|927|927|

The split repairs n=21609 and 21837 (pivot 19), and n=22026 (pivot 29). debits.csv also includes K=4,8,16. On the fresh interval all 73 remaining targets lack a successful directed candidate among the first 32 endpoints by direct primality. The first successful ranks for these 73 range from 33 to 124, median 42. All 1000 fresh targets independently have a six-center; this sample contains no member of E*.

## 4. A finite catalogue can fail even with a genuine prime complement

At n=4290, p=541 is in Q6 and q=8039 is prime. The four neighbours have least prime divisors 23,29,5,83 in increasing-position order. The three not divisible by 5 all survive the cutoff 17, yet all four neighbours are composite. The index has six-centers. In the progression q=8039+Dk, D=660·23·29·83·7·13·17, n=(541+q)/2 is always a multiple of 330 (the R15 diagonal obstruction). The same four divisibilities persist, and the three indicated neighbours stay coprime to 510510. Lean verifies the identities and gcd(8039,D)=1. Dirichlet gives infinitely many primes q in this progression (informal use; Mathlib.NumberTheory.LSeries.PrimesInAP).

More generally, fix any finite catalogue A containing 541 and any cutoff z≥17. Preserve q=−541 modulo 660. For each prime 7≤r≤z not already dividing 660 avoid the at most five residues 0,±6,±12 modulo r. The prescribed class modulo 660 already avoids divisibility of q and the three neighbours q−12,q−6,q+12 at 2,3,5,11. For every distinct nonzero offset h=541−p+d with p in A and d in {0,±6,±12}, choose a distinct prime r_h>max(z,|h|,11) and impose q=−h mod r_h. All conditions are compatible by CRT and the combined residue is a unit. Dirichlet gives arbitrarily large prime q, so all catalogue right entries except the distinguished value q are composite (take q large enough that every assigned divisor is proper). For an anchor whose right complement equals q, its neighbours are all composite. Therefore no catalogue anchor can serve as a summand with qualified complement, although one complement is prime and three of its neighbours pass the prescribed cutoff. This strengthens R16's all-composite complement obstruction in a different direction and extends R15's single-anchor progression. It proves neither membership in E* nor failure of A240712. The general CRT/Dirichlet argument is informal.

Next: bound the joint occurrence of q and q±12 for variable genuine Q6 endpoints, using the absence of six-centers. In Goldbach terms this requires the same p at totals 2n and 2n±12. A flexible pool must also survive the finite-catalogue obstruction. The main missing estimate remains a positive lower bound for at least one directed witness at each residual target.

## Verification

Use project Lean 4.33.1 and R2 FixedGap/NearbyCover and R25 Residual on LEAN_PATH. Compile Isolation.lean, Slots.lean, Forest.lean. All 15 printed declarations were audited; only propext, Classical.choice and Quot.sound occur. None uses sorryAx or a project axiom. Python standard library: run python round26/check.py to reproduce the three CSV files, exact comparisons, and cutoff-17 classification. The finite counts, mathematical applications of Dirichlet, and proved structural implications are separate results.
