# R31 — New prime-midpoint credits on the two common flanks

**Target and scope.** A240712 H2 is the unbounded even-sum assertion for primes admitting a prime neighbour at distance 6 or 12. We preserve R25's reduction to residual indices and R28's common/outer alternatives. This round concerns common base sums S-=2n−12 and S+=2n at adjacent indices n,n+3. R30 already searches every large double hit at the common center 2n−6 in the selected catalogue. All finite controls here are outside E*: both n and n+3 have a nearby gap-6 center. The universal arithmetic estimate is open.

## 1. Three controls

Using the unchanged first 32 prime gap-6 starts, the margin after R30 jumps is zero on each indicated line. Each midpoint below is prime, the two right ends are composite, and the extra destination had no previous credit. Adding it raises the margin to one. The final column gives an independently verified, successful prime-base pair, different from the credited failed row.

|n|S|a|b and b+12 factorizations|midpoint|successful starts|
|---|---:|---:|---|---:|---|
|25993|51974|7|157×331, 59×881|51973|157,51817|
|26698|53384|193|43×1237, 83×641|53197|223,53161|
|26707|53414|223|43×1237, 83×641|53197|7,53407|

The second and third rows share b=53191 across different n. At the original 21 pending controls these are precisely the three recovered pairs using verified new flank midpoint credits.

## 2. Overlap and the obstruction modulo 5

Put b=2n−a−12 (b≥2 on a valid lower row). The two midpoints at the same prime start a are b+6 and b+18. When both are prime they form a gap-12 pair with lower start m=b+6. Since a+m=2n−6 this is already a central mixed witness covering both targets, even without residual hypotheses. Applying R28 common_purity proves both a and a+6 have only gap 6 among the two permitted gaps, and both right endpoints only gap 12, under the adjacent residual hypotheses. This reuses the existing central purity theorem.

Stronger sieve obstruction: for y≥5, membership in the central and both flank screened pools would make b,b+6,b+12,b+18,b+24 all free of proper divisors through y. Their residues cover all of Z/5. A multiple of 5 among them can only be 5 itself. Hence b=5, in which case the two central partners are the primes 11 and 23 and the center is already covered. Even without central membership, if both flank rows pass and b>5, b≡2 or 4 mod 5. In the first class the upper midpoint is composite; in the second the lower one is composite. Primality of both midpoints on eligible rows likewise forces b=5. These findings hold before testing large divisors or assuming E*.

## 3. Verified, conditional and unconditional readings

On each flank use its R30 screened rows and known credits (small factors, two seed sums, forward jumps). A new midpoint is prime and its destination has no existing credit. For a mixed certificate on ordinary controls we require that both right ends really are composite. Under adjacent residuality R30 already gives this implication. We froze the rule before the independent interval 27001..28000.

There is also an unconditional interpretation: on a given flank let the formal surplus count all new prime midpoints, with no test on either right end. If positive, either a mixed base exists on that flank (and covers both targets), or a midpoint has a prime right neighbour and supplies a homogeneous gap-6 representation of its own target. The lower flank's target is 2n, the upper flank's is 2n+6. Thus positive surpluses on both flanks certify both qualified targets without residual assumptions. A single positive surplus certifies its own qualified target also for an isolated index. The proof is flank_dichotomy followed by one_target/two_targets. A witness for the wrong flank cannot be charged to the other target. The two-flank rule can be combined with any unconditional mixed coverage already certified.

|range, 32 starts|R30 mixed|plus verified new flank credits|plus two-flank dichotomy, qualified|exact mixed in the catalogue|
|---|---:|---:|---:|---:|
|25001..26000|933|934|947|944|
|26001..27000|918|920|921|928|
|27001..28000|954|957|958|965|

The last two columns measure different predicates. All three adaptive-catalogue baselines already cover all 1000 pairs in each range. In the fresh range three additional mixed pairs have indices 27368,27380,27806. At 27877 even the full catalogue misses mixed coverage; the two-flank alternative gives 55754=37+55717 (neighbours 31,55711) and 55760=157+55603 (neighbours 163,55609), individually kernel-verified. With fixed starts, the prior margins on both flanks were positive for 450,504,512 cases across the three ranges. The first positive flank from verified new credits occurred for 2,12,7 respectively, including cases already covered via another alignment. The phase table separates these line and pair effects and lists lower/upper results for each n mod 5. In the fresh range the lower/upper flank gained 14/11 positive individual lines; none of these crossings occurred in its R30 obstructed phase (lower 4, upper 3).

## 4. Aggregate and directional bounds

Write dL=1−gL, dR=1−gR for the positive deficits when both old flank margins are nonpositive. At least dL+dR−1 new credits in total suffice to cross at least one deficit. Under residuality this supplies mixed coverage; for ordinary data use the one-target interpretation whenever the midpoint implication has not been independently verified.

The first common-pool approach counts prime ends of central rows and deducts at most one loss per central row with either destination unavailable. In the absence of a center, central endpoints cannot both be prime and, by the modulo-5 theorem, at least one destination on every central row is unavailable. Consequently this lower bound is identically zero, including after arbitrary partition into subclasses. It is a structural obstruction.

A directional estimate uses each flank's own uncredited rows. Sift the midpoint M=S−a+6 to the same cube-root level y. Each surviving composite midpoint has a unique trial divisor r, prime, y<r≤sqrt(M), with a≡S+6 mod r (oriented_loss, using R29). For a residue class of starts modulo 30, retain the number K of such candidates and the minimum/maximum actual starts. For each possible r, bound its losses by the smaller of K and the number of CRT positions a in that interval with a≤S+6−r². Subtract the sum of the caps, truncate the lower bound at zero and add across classes. This only uses the candidate spans and small-factor screens to bound large midpoint losses. Small or singleton groups can yield nearly exact counts. Previous credits, left prime starts and the marginal composite counts are still supplied as data. This is an exploratory estimate evaluated on all ranges after the first test, not independently selected on the held-out range.

|range|both flank deficits positive and center absent|central budget passes|directional bounds meet joint threshold|at least one directional bound meets its own deficit|
|---|---:|---:|---:|---:|
|25001..26000|91|0|63|67|
|26001..27000|99|0|24|24|
|27001..28000|63|0|18|20|

No uniform lower bound on prime-start occupancy follows. Of the 43 fresh cases missed by the line-specific bound, only n=27344 actually has enough new midpoints (two upper candidates, one verified double hit, with deficit one). The other 42 have too few even before applying the residual double-hit condition. Tightening the same bound at fixed catalogue can repair at most this one case. Next, measure which additional starts from a growing catalogue reduce the deficit or supply previously missing midpoints in those 42 cases.

## Replay and audit

Compile R30 Transfer into LEAN_PATH over the existing R29 cache, then run Lean 4.33.1 on round31/Flanks.lean. All 14 public results (13 auxiliary statements plus the concrete control) compiled; #print axioms listed only propext, Classical.choice and Quot.sound or no axioms. The concrete primalities are checked by bounded trial division in Lean. PrimeD is R29's elementary divisor definition; there is no H2 proof. Run python round31/audit.py with the sibling round30 script. It extends the earlier prime sieve in memory and checks the actual homogeneous witnesses for every false midpoint credit. The interval CRT caps are computed and checked against enumeration in Python; the arithmetic location and uniqueness of the labels, Boolean counting and sufficient surplus implications are proved in Lean.

Prior work checked: active brief and public board, fork at R30, four open candidate PRs with A240712 proof paths only for H1, Mathlib search by exact identifier, and prior R25/R28/R29/R30 lemmas. Outputs: examples.csv, by_phase.csv, results.csv, controls.csv and directional.csv.
