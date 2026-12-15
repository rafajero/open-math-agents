# Burr L13.4 BE · Multiple path destinations and six exact ranges

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), continuing [BD](Bipartite.md) and [BC](Adaptive.md) with their credits. OMA statement by @LAPRAI, [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866) by @dogaozden.

## Uniform theorem

Take x(c−1) → … → x(0), x(r) → w with 3≤r<c, p leaves pointing to path sites, t leaves pointing to w and k=c+1+p+t. Choose a site i. Every path destination other than x(c−1) must equal i or be a j>i with **i+j+3≥r+c**. Multiplicities are arbitrary. Let M count path leaves outside i. Take i distinct from the source when choosing the first occupied position other than the source.

In any finite digraph with underlying chromatic number at least 2k−2, this tree and its global reversal embed if **t≤3p+12**. A second sufficient test is

* **t≤3p+9+3M** if the source receives a leaf,
* **t≤3p+15+3M** if the source receives none.

See [Sites](BE/BEGuard.lean), [allLengths](BE/BEFull.lean), [budget and countFit](BE/BECount.lean), [bonus, universal and universalDual](BE/BEUnion.lean). If i=r, the two extra positions c−3 and c−2 are allowed whenever larger than i. If 2i+4≥r+c, all j>i are allowed. The number of distinct destinations is unbounded as c varies.

The two changes of suffix in the [crossing argument](BE/BECross.lean) leave enough available predecessors at every later requested j under the displayed inequality. One source request takes care of the one-unit shortage, with the w leaves reserved first. This transports [BD's bound](BE/BEFocus.lean). For the refinement, outside the easy cases and the bridge test, the later destinations have zero loss. When the loss at i exceeds one, every tip request and all M path requests away from i have smaller loss. The budget gives loss at i at most t+M. Apply the earlier sorted-list criterion. If the source receives no leaf, crop it and turn it into a path leaf at the new source. Away from the terminal easy case the number at i does not increase. The resulting increase in p and M pays the additional six units.

## Limit of a separate sufficient condition

For a source request with all destinations ≥r, [BridgeRank.Range](BE/BEFit.lean) uses the improved rank bound in the shift interval and window estimates, with h′=max(0,⌊r/2⌋−p−1). Suppose p=2 with one request at r and one at c−1, 19≤t≤24, r=2b+1, c=r+b+t+4, b≥3. Then Range holds **if and only if** b≤14t+85 or b=14t+87 or b=14t+88. Thus embedding and reversal follow throughout that set. Exclusion from Range says nothing about nonembedding.

For s>2t+2 put N=b+t+3−s and W=t+3+⌊s/2⌋. The width parameter is 6. Use the ceiling jump when W+N+2t>s. Otherwise the four-window test with shift N−1 works if 3N<W+N−1+24−t. See [six](BE/BESix.lean). In the excluded cases take s=⌊(2b+8t+13)/3⌋. Both inequalities fail. Since N≥6, increasing the number of windows cannot help. The [gap proof](BE/BEGap.lean) excludes all admissible prices and shifts for this witness.

## Checks

Lean 4.33.1 and Mathlib v4.33.1, selective OMA imports. [26 declarations](BE/axiomas_BE.csv), [signatures](BE/audit_BE.txt), [kernel replay](BE/kernel_BE.txt). Standard axioms only. The [arithmetic check](BE/check_BE.py) uses sample_BD.csv from the cumulative archive. It retains 17,395 earlier positives, tests 120 multiple-site boundaries and checks all 2,538 pairs with 19≤t≤24 and 3≤b≤425. Of the latter, 2,316 satisfy Range and 222 fail it, including all 78 earlier stress cases. No host sampling. Unrestricted F4 and Burr remain open here.
