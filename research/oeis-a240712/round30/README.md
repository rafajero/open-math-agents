# R30 — Transfer of double-hit credits and a residual midpoint bound

The target is the unbounded tail H2 of A240712. R25 reduced it to mixed gap-6/gap-12 representations on E*, after removing all homogeneous witnesses including near-diagonal ones. R28 classified pairs of targets at n,n+3 using five base sums S_j=2n−18+6j. A positive count on any common sum j=1,2,3, or positivity at both j=0,4, covers both targets. R29 gave the exact count N−U−V+D in any screened catalogue, where D counts simultaneous composite partners b=S−a and b+12. Here a,a+6 are prime and small primes themselves pass the roughness filter.

## Which credits matter?

We reproduced the 48 fixed-32 controls, n=25001..26000, where the exact certificate passes and the cutoff max(r,s)≤2y fails; y=floor(cuberoot(2n+18)). Their minimum numbers of extra anchor/sum credits are 1 on 41 indices, 2 on 6, and 3 on 1. Computing costs for a common route versus the sum of both outer costs gives 35 cheaper common, 10 cheaper outer and 3 ties. credits.csv lists all available large credits at all five sums, with the number needed for each viable line; blank means that even the full count on that line is nonpositive. The options and required cardinality describe every minimal choice on a line. controls.csv retains all five margins before and after transfer.

* n=25001: a single extra credit at S=49990, a=41, b=49949, r=199 on b and s=47 on b+12, raises its margin from 0 to 1. Under the fixed seed rule below S=49990 is not searched directly; two labels discovered at S=49996 propagate to S=50002, raising its margin from −1 to 1 instead.
* n=25010: at S=50002, the bases 53 and 233 have b=49949 and 49769, with labels (199,47) and (157,67). Both credits are necessary. At S=50026, a=257 uses b=49769 again and one credit suffices. A +24 jump from 233 to 257 works even though 245 is composite. These anchors transfer a correction for a failed candidate.

## Frozen comparison and held-out range

All rules use the same catalogue across the five sums. Start with all small double hits (both trial primes ≤2y). Search all remaining double hits directly at j=0 and j=2 only. This seed policy was chosen before evaluating the gain, documented in the R30 plan note and kept fixed. For +6 transfer, carry the same b forward if the destination has a screened eligible left pair; a missing intermediate base stops that chain. For forward jumps by 6h, retain all b found at earlier seed sums and test destination eligibility directly. Deduplicate by b per sum. Search cost is incurred at the two seed sums; all methods also use the R29 marginal counts. A backwards check from each destination verifies the propagation code. Direct primality verifies the full count. Numbers below are target pairs certified out of 1000.

|fixed 32 starts|short|two seeds alone|successive +6|forward jumps|full credit|
|---|---:|---:|---:|---:|---:|
|25001..26000|896|922|931|933|944|
|26001..27000|860|901|916|918|928|

On the original 48, 26 are recovered directly, 9 more by successive transfer and another 2 by jumps; 11 remain. In the independent range the corresponding increments are 41,15,2, leaving 10 of the 68. In the R28 variable catalogue (up to floor(sqrt(n)) eligible starts screened at 17 on at least one alignment) all five methods certify all target pairs in both intervals. The individual-sum counts in results.csv expose differences masked by this ceiling. Every sampled n and n+3 had coverage via a nearby gap-6 center at k or k±3, so all are ordinary controls outside E*.

## Lower bound using residuality

If n is residual, x is a gap-6 endpoint, b+6 is prime and x+b+6=2n, both b and b+12 must fail primality. Otherwise b+6 would itself be a gap-6 endpoint and (x,b+6) a homogeneous witness at that target. This uses the R25 exact relation to A240713 centers and near-diagonal cases. For adjacent residual indices n,n+3 the five alignments yield this midpoint test:

|S|complement to b+6|target|extra condition beyond a,a+6 prime|
|---|---|---|---|
|2n−18|a+12|2n|a+12 prime|
|2n−12|a+6|2n|none|
|2n−6|a|2n|none|
|2n|a|2n+6|none|
|2n+6|a−6|2n+6|a≥6 and a−6 prime|

A prime midpoint satisfying the table gives a double-hit credit on a screened row without knowing either divisor. Take the union with independently certified rows, counting each destination once. If its cardinality exceeds U+V−N this base sum succeeds. The Lean theorem residual_base_surplus applies to an arbitrary n-dependent subcatalogue; all terms refer to that same list. The first two common sums in the table admit this local credit with only n residual. The remaining gap is uniform positivity on one common sum or on both extremes. Isolated residuals remain open as a class.

**Modulo 5.** In a screened pool at level y≥5, a certified midpoint row at S≡1 mod 5 must have a=5. The five values a,a+6,b,b+6,b+12 cannot all avoid multiples of 5 on this alignment. The two left values and the midpoint are prime, while the two right ends are rough composites by residuality. Only a can equal 5. At the upper extreme for 5|n, the eligibility condition requires a≥6, so the stated midpoint test contributes zero there. Unconditional divisor credits remain available. Exactly one of the five sums is 1 modulo 5, leaving at least two common alignments outside this obstruction.

For diagnostics only, conditional.csv evaluates the conditional union inequality on ordinary primes. With fixed bases it passes on 990 and 939 pairs respectively; 49 and 18 of those pairs lack actual mixed coverage in the catalogue. The residual hypotheses fail on these controls, so these numbers are not certificates of mixed coverage. The separate comparison above uses only unconditional credits.

## Validation and next step

Reused R25 Residual, R28 Adjacent and R29 PairSieve. Checked the public brief, board and four open candidate proof PRs (only H1 paths for A240712), and searched Mathlib by exact problem identifier. No solution to H2 was identified. Use pinned Lean 4.33.1 and the R29 dependency chain. Build PairSieve.olean on LEAN_PATH, then run lean round30/Transfer.lean. Thirteen public auxiliary theorems compiled and #print axioms yielded only propext, Classical.choice and Quot.sound. PrimeD is the R29 elementary divisor predicate. Run python round30/transfer.py to reproduce the four CSVs with the standard library. The official target is unchanged.

Next, use the modulo-5 obstruction to select the remaining common alignments and seek an n-dependent lower bound for distinct screened prime midpoints outside the already credited set. The missing input is how many prime starts a,a+6 occupy the required classes.
