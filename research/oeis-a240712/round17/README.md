# Round 17 · Shared Goldbach centers and variable anchors

The official tail H2 still asks for a representation of every 2n with n>300 by two qualified primes. A prime qualifies if it has a prime neighbor at distance 6 or 12. H1 is proved; the official brief still lists H2 open. The results below are auxiliary.

## 3. Packing at the shared total

Part(T,p) means p is the smaller summand in a Goldbach partition of T, including equal summands. A240713 counts partitions with another smaller summand 6 or 12 away. When both centers at T=2n are absent, no two smaller summands differ by 6 or 12. In any L consecutive positions a,a+6,...,a+6(L−1), at most ceil(L/3) positions can then be smaller summands. Proof: group indices by floor(i/3); two distinct indices in a group have forbidden difference. The ceiling is sharp for abstract sets by selecting every third position. This uses only the two absences at T, not the four further absences at neighboring totals. Any lower bound of floor((L+2)/3)+1 on the count in a single such progression forces an actual center and thus H2 at n. There is no known such concentration estimate here.

## 1. Exact coverage of the four-slot test

With T=2n, write a mixed witness as lower prime-pair bases x,x+6 and y,y+12 with T=x+y+6j, 0≤j<4. The selected summands are x+6(j mod 2) and y+12 floor(j/2). Shared.lean proves that the finite set of (x,j) satisfying these primality and range conditions has positive cardinality iff a mixed repair exists. No ordering between x and y is imposed; overlapping, reversed and equal bases are included. The guard excludes artificial witnesses from natural subtraction. These are counts of certificates; a partition can have several certificates.

For an individual witness, the separated two-prime test of round 16 detects exactly j=1 or 2 with 2x+18≤T. Indeed z=T−x−12 has x+6≤z exactly under this inequality; y=z+6 for j=1 and y=z for j=2. Branches 0 and 3 always escape this particular test. Middle branches also escape when the bases are reversed or too close: for j=1 the necessary separation is y≥x+12, and for j=2 it is y≥x+6. Another certificate at the same target may still be detected.

## 2. Exact minima up to one million

Using round 15's 1007 diagonal-blocked classes, enumerate every 300<n≤1000000. The minimum is over actual smaller summands of mixed partitions, not over lower bases.

| Set | Targets | Without mixed repair | Largest minimum | All maximizers n |
|---|---:|---:|---:|---|
| Diagonal blocked | 435803 | 0 | 2011 | 561514 |
| Multiples of 330 | 3030 | 0 | 283 | 593340, 818730 |

At the three extrema the larger summands are 1121017, 1186397 and 1637177 respectively. minimum.csv gives the full histogram. The sieve computes both endpoint types for each prime including positive and negative neighbors. Scanning in increasing order gives the minimum; a separate four-shift enumeration verifies each extremum. These indices are not asserted to be in E6.

## 4. Local survivors for every target and branch

For j=0,1,2,3, put s=2n−6j. At prime p the forbidden residues for x are 0, −6, s and s+12. The exact survivor set modulo 2310 is the CRT product of their complements for p=2,3,5,7,11, for each n and j individually. The product of their sizes is the exact count. checks.py implements the formula and independently enumerates every (n mod 2310,j) against the gcd wheel. Each of the four branches has 21 to 128 residues for every target. wheel.csv gives the complete histogram; the per-target residue sets are recovered with local(n,j,p). Earlier rounds 5 and 7 already establish wheel admissibility and spacing; this calculation quantifies individual branches. A common survivor for all branches is not claimed.

The unit rule classifies the case with all four primes >11. If any actual prime endpoint is ≤11, its lower base is necessarily 5,7,11: the bases 2 and 3 cannot start either prime pair. For each fixed j the remaining candidates are exactly x=b or x=s−b for b=5,7,11 (require nonnegative bases, then test all four primalities). This covers prime-equals-divisor exceptions without counting a composite as prime. The minimum-summand computation includes these cases.

## 6. A logarithmic obstruction on the exact progression

Write I(k)=98017920+B k with B=232792560. For b,A satisfying A+1<H=2I(b), set L=lcm{H−a:0≤a≤A}. At each k=b+(t+1)L, the complement 2I(k)−a=(H−a)+2B(t+1)L is composite for every a≤A. Its proper divisor H−a exceeds 1. lcm_block formalizes this periodic obstruction.

Here is an explicit inversion in n (informal). For any b choose A=H−2 and t=0. Now L=lcm(1,...,H), and n=I(b+L)=H/2+BL≤(B+1)L. Each prime partition of 2n, including any qualified one, must have smaller summand p≥H−1. Since log L=ψ(H)≤(log 4+4)H by Chebyshev, necessarily

    p ≥ log(n/(232792561))/(log 4+4) − 1.

All logs are natural. The indices are unbounded as b grows. This is a lower bound conditional only on the existence of a partition at the constructed index, not an assertion that a partition exists there or that the centers fail there. The sharper bound ψ(H)≤H log 4+2 sqrt(H) log H also gives liminf p/log n≥1/log 4 along any unbounded represented subsequence. The analytic inversion uses the existing Mathlib.NumberTheory.Chebyshev theorems psi_eq_log_lcmUpto, psi_le_const_mul_self and psi_le, checked against their statements; the composition with this construction is informal.

## Verification and next target

Lean 4.33.1, seven declarations audited by #print axioms in Shared.lean, all within propext, Classical.choice, Quot.sound. No sorryAx or new project axioms. Reused round2/NearbyCover, round15/Exceptional, round16/Residual's local argument, and Mathlib finite cardinality and lcm lemmas. Compiled with Exceptional.olean on LEAN_PATH. Run python round17/checks.py for both CSV files. Compared the official brief, the two OEIS entries, prior fork work and the relevant Mathlib sources. Next investigate the Goldbach count against the maximum independent subset among wheel-admissible smaller summands in short progressions, especially at weak centers: a strict excess guarantees a center, while near-extremizers identify configurations requiring mixed repair. No uniform inequality or full proof yet.
