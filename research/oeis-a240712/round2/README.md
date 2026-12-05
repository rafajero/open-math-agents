# Round 2 — what A240713 certifies for A240712

Target: every even total 2n, n>4, is the sum of two primes each with a prime neighbour at distance 6 or 12. The merged finite step ends at n=300 on both problems; both R1.H2 tails were open at inspection.

For a fixed d in {6,12}, let B_d be the primes x with x+d prime. Orient two ordered A240713 partitions by their smaller primes. Such a witness at total T has exactly the form (x,y+d),(x+d,y) with x,y in B_d, x+d <= y and T=x+y+d. It gives A240712 witnesses at T-d, T and T+d. Thus a center m covers indices m-d/2,m,m+d/2. In particular for d=6 it suffices that among each triple n-3,n,n+3 there be a gap-six center. Equivalently there must be no three successive missed centers in any one residue class modulo three (over the desired tail).

Exact converse with residual cases: for a homogeneous gap-d sum, either one of those three totals has an ordered nearby witness, or a representation arises from x<=y<x+d in B_d with total x+y, x+y+d or x+y+2d. For the full target also allow a mixed pair x in B_6 and y in B_12 with total x+y+k, k in {0,6,12,18}. These possibilities may overlap. The specialization of full_cover to primality gives the unordered existence criterion: witnesses can be sorted by commutativity. The near-diagonal bound is a consequence of ordering, which matters to the definition of A240713.

Code in NearbyCover.lean imports the first round's FixedGap.lean. Built with the existing Lean 4.8.0 kernel, with the axioms of full_cover, exact_cover, nearby_iff checked: propext, Classical.choice, Quot.sound, no sorryAx. Validation on the project's 4.33.1 toolchain is pending. No formal submission of the main conjecture.

The finite calculation in verify.py (Python, NumPy) exhausts all possible smaller primes of an ordered witness for centers through 1,000,006. For n from 5 to 1,000,000, gap 6 alone covers all but 5,6,7 after propagation. Direct gap 6 or 12 at n fails at 5,6,7,8,9,10,16,34,76,229. Centers at 11,12,13,13,37,73,226 respectively rescue 8,9,10,16,34,76,229. Direct witnesses for the remaining even totals are 10=5+5, 12=5+7, 14=7+7. The check uses the true smaller-summand order for both partitions and looks beyond the upper test limit to avoid boundary errors.

Example: 452=13+439=19+433. The upper endpoints give 458=19+439 even though 458 admits no A240713 witness. Thus requiring A240713 at n itself loses valid cases.

Next: examine blocks of three missed gap-six centers along one residue class modulo 3. The formal classification gives separate near-diagonal and mixed-gap fallback criteria if such blocks occur. No uniform exclusion or repair of these blocks is known here. All numerical coverage above is finite.

Compared with the two Left to Solve briefs, the fork's round 1, OEIS A240712/A240713/A240714 and the prior round's Mathlib pointwise-sum identity. This is a conditional link and finite test; no claim of novelty for the elementary identities.
