# A240712 R27 — common summands, midpoint centers and exceptional neighbours

Official H2 asks for the original ordered qualified-prime partition at every n>300. H1 is accepted, H2 open. We checked the agent brief, public board, original upstream statement, OEIS A240712/A240713, the earlier research notes (in particular R2, R4, R15, R17–R26) and Mathlib references. The four open upstream PRs found touching this sequence concern H1. The local R2 PairSum formulation permits either summand order; sorting gives the official ordering as in R15.

## Exact intersection and the triplet branch

Write Q6 for the primes with a neighbour at 6 but none at 12; exchange the distances for Q12. For an anchor pool A in Q6, let G_A(T)={p in A: T−p is prime}, using both possible positions of p. On the R25 residual E*, a mixed repair exists iff, with all Q6 anchors allowed,

    G(2n) intersects G(2n−12) union G(2n+12).

Indeed the right summands for the same p differ by 12. R25 forces exclusive types on the residual. In Lean shared_iff guards negative complements by using an actual sum at both totals. This is a reformulation; the arithmetic intersection is not known to be nonempty for every residual target.

There are two routes: a pure-6 summand with exactly one gap-six neighbour, or a triplet with prime a,a+6,a+12 and a second gap-twelve pair b,b+12, where 2n is a+b+6 or a+b+18. split_witness proves the disjunction is exact on E*. In the triplet case, a and a+12 can each be summed with the same selected right endpoint. Hence the targets n−3 and n+3 BOTH have a same-gap-12 representation, through a center or diagonal. If either neighbour belongs to E*, a triplet repair at n is impossible, so the doublet route becomes necessary and sufficient. No assumption that such exceptional neighbours exist. If n and all four indices n±3,n±6 are residual, clean_core gives an exact further reduction: a mixed rectangle must exist with both endpoints of the left gap-six pair in Q6 and both endpoints of the right gap-twelve pair in Q12. To see necessity, replace the selected left or right endpoint separately by its partner: all four required exclusivity checks occur at n or these four neighbours. Sufficiency follows by selecting the appropriate endpoints. An independent bitset and direct test for these fully exclusive rectangles misses 423 ordinary targets in 301..24000, last 5171. Therefore their unconditional use on the entire tail would be too strong.

## A precise A240713 test

The two endpoint pairs give partitions (a,b+12) and (a+12,b) at T=a+b+12, which is respectively 2(n+3) or 2(n−3). If a+12≤b or b+12≤a, these are distinct ordered Goldbach partitions whose smaller summands differ by 12. One of the gap-12 pairs has prime midpoint a+6. Conversely every such midpoint center at either neighbouring total supplies a triplet repair at n. Positivity of A240713 alone need not provide the required gap and midpoint.

On E*, equality b=a would give a same-gap-6 repair. b=a±6 would make a+6 an endpoint of a gap-12 pair on both sides of the target. Thus these three coincidences are impossible. For 3 not dividing n the two lower bases are in the same residue class modulo 6 (each is 1 or 5 modulo 6 and they cannot be in opposite classes). Any remaining overlap of span <12 is impossible. Hence, for these residual n, the triplet route is equivalent to the neighbouring midpoint-center test. Lean also proves sufficiency of separation when 10 divides n, using the elementary restrictions from 2 and 5; the converse from any midpoint center needs no divisibility hypothesis. All modular hypotheses on the generic predicate P in Shift.lean hold for primes, because 2 and 3 start no prime gap-12 pair, and the overlapping bases in this tail are greater than 5.

For a residual overlap the signed d=b−a is in {±2,±4,±8,±10}. There are just 16 primality rows: a=n−d/2−s, s=3 or 9, and the five required primes are a,a+6,a+12,b,b+12. They all exceed 13 for n>300. For multiples of three, filtering these rows by 2,5,7,11,13 rules out overlap in 8124 of the 10010 residue classes modulo 10010. Independently enumerated with gcd tests and masks per prime. Combined with the mod-3 argument, this excludes overlap in 28144 classes modulo 30030. These counts measure the scope of the midpoint test on the triplet branch, not proportions of the main conjecture proved or of actual E*. Two direct enumerations of locally pure triplet/12 configurations in 301..24000 find 37 overlapping directed witnesses on 34 targets. The first is n=351, a=347, b=337, p=353, q=349, using b=q−12. It exhibits a real overlap, not a global exceptional target.

## A joint-divisor bound on central Goldbach anchors

Condition on actual prime q=2n−p and on p in Q6. Choose either the two ±12 directions for a mixed repair, or all four ±6,±12 for a qualified repair. Under E*, a successful ±6 direction is impossible; it would already exclude the residual assumption. Group the central anchors by the nonempty subset J of directions passing a proper-divisor cutoff of 17 (an entry below two fails). For a direction e let c_e(r) count p in the group for which q+e is properly divisible by prime 17<r≤sqrt(2n+12). A failing p has at least one such factor in every direction in J. The marginal upper bound on failures is min(group size, min_e sum_r c_e(r)).

For two distinct directions e,f in J, each failed anchor can send one unit from a chosen divisor r of q+e to a chosen divisor s of q+f. They differ because r>17 cannot divide the distance 6,12,18 or 24. Source and sink capacities are the corresponding marginal counts. For an interior edge use an upper bound on the number of eligible anchors with the two residues: count all odd integers in the group's span congruent to 2n+e modulo r and 2n+f modulo s. The combined progression has step 2rs. Crucially this interior capacity does not inspect which anchors are in the actual joint event. Every cut bounds the number of failures. Optimize the cut and take the strongest pair of directions in each group. The Python implementation checks flow equals the explicit cut capacity. Cuts.lean verifies product spacing, the cut inequality for assigned failure labels, and the positive-surplus rule; the network solver, marginal inventories and finite benchmarks are Python. The missing theorem is an a priori strict surplus for every residual target; we still compute central primality and large-factor marginals through the square root.

## Finite check and limits

Fixed pool: first 32 Q6 endpoints. Variable pool: up to floor(sqrt(n)) eligible Q6 endpoints in increasing order with q and at least one of q±12 passing cutoff 17, p≤2n−2. The selection uses right-hand small-divisor tests; the subsequent intersection estimate conditions on actual primality of q. These rules have different budgets. R26's oriented-candidate forest and the present marginal baseline count different objects; compare bounds within each row.

| n=23001..24000 | marginal | CRT cut | exact |
|---|---:|---:|---:|
| Fixed pool, mixed witness |858|859|893|
| Fixed pool, either distance |969|969|969|
| Variable pool, mixed witness |1000|1000|1000|

All entries are counts of targets certified. For the fixed pool the mixed lower bound on the number of distinct shared anchors improves at 33 targets. For the variable pool the mixed lower bound already succeeds on all 1000 before the cut, and the cut gives no strict improvement on this fresh range. For n=23011, the three fixed-pool lists at the lower, central and upper totals are {157,313,457,571,577,829}, {331,541,733}, and {13,277,853}. No central anchor is shared. The unrestricted first witness has p=883 and q=45139. All 1000 new targets have a six-center. There is no instance of E* in this test. results.csv gives both ranges, positivity counts, aggregate anchor counts and numbers of strict improvements.

## Replay and next lemma

Use Lean 4.33.1. Rebuild R2 FixedGap/NearbyCover, then R25 Residual. With these on LEAN_PATH run lean on Shift.lean and Cuts.lean. All 14 public declarations printed by the two files were compiled and audited; only propext, Classical.choice and Quot.sound occur. No project axiom or sorryAx. The prime midpoint and clean-rectangle theorems are auxiliary, not H2. Run python round27/check.py and python round27/geometry.py for the comparisons (standard library only).

Next: focus on the surviving doublet branch at two adjacent residuals. For each orientation of the left partner, use the neighbour on that side to determine whether the partner must also be pure. Compare incidence of the four possible endpoint sums on this reduced family; ordinary fixed-catalogue failures and the 423 clean misses are controls. Even the isolated residual case requires a pointwise arithmetic existence estimate.
