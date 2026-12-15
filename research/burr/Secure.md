# Burr L13.4 AU · one choice of the fork for unbounded arms

Partial result by @rafajero with Codex for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), statement by @LAPRAI. Extends [AR–AT](DownCut.md). The unrestricted F1 case and Burr's conjecture remain open.

## Scope

Take x(c−1) → … → x(0) and x(r) → w with c=r+a+1 and r≥3. Add p leaves pointing to the path and t leaves pointing to w, allowing repetitions. Write d=p+t and k=c+1+d. In F1, t≥1, at least one leaf points to the source x(c−1), and every path request j has at least h(j) path requests of strictly smaller price. The price is 1 below r, ⌊(a−1)/2⌋ at r (truncated subtraction), and ⌊(c−j)/2⌋ above r.

Every finite digraph with underlying chromatic number at least 2k−2 contains this tree as a subdigraph, and also its global reversal, if any one of the following holds.

* r≤9.
* min(2⌊a/2⌋, 2p) ≤ r+2t.
* No path request lies below r−1.
* Every requested j≥r satisfies 2⌊(c−1−j)/2⌋ ≤ r+2t.

In particular the condition p≤⌊r/2⌋+t works for every a. As a consequence all a≤13 are covered, but the proof does not induct on the arm length.

## Choosing the fork

Use the asymmetric critical subrelation and the three certificates of [AT](DownCut.md). Here r≥4 and a≥2. A chain from x is q(0)=x, q(i+1) → q(i), with strictly increasing ranks. Say that x is deep if it admits a chain of length a. One can choose a fork with pivot x, lower exit y and tip w, with a chain at x avoiding w, such that at least one of the following holds.

1. The rank of w is below that of x.
2. The tip is deep.
3. On every length-a chain at x, every vertex is deep.

To see this, suppose all three options fail for every fork. In the AT coloring proof the pinning rule still applies to descending arcs and to arcs ending at deep vertices. In particular a rising arc from a high deep vertex to another deep vertex exactly a ranks higher forces every length-a chain from the first vertex to contain the second. The ranks up to this occurrence increase by one at each step, by the descending pinning rule. The occurrence must be last. The chain ending there can be continued, making every intermediate vertex deep. Hence option 3 reinstates the pinning rule even against shallow neighbors at precisely the exceptional step of the palette argument. The rest of the coloring gives the same contradiction as in AT. See Secure.pin, traceChain, isolated, palette and branch.

Prefer option 1 whenever available. Minimize pivot rank in the preferred class, then the rank of y. The AT estimates below the pivot survive. If the rank of w exceeds r, either w has at most one descending exit of rank above r, or no path vertex of higher rank points to w. Indeed in option 1 appending w yields depth at w. In options 1 and 2 two such exits there would yield a forbidden preferred fork. In the remaining case a higher sender on the arm is deep by option 3. It would have two distinct descending high exits, to w and to its preceding path vertex. There is no preferred fork anywhere in this case.

At the terminal cut write m=c+d−1, I for the number of predecessors in the pool, δ for those of rank above r and at most the target rank, b for the descending high exits and J for internal pool senders. Let E count the internal senders of strictly higher rank. We have J≤c and J≤δ+E with E≤a+1. When b≤1 use 2m+1+δ≤2I+r+b. When E=0 use 2m+1+2δ≤2I+r+2a. At a smaller cut s the simple certificate 2m+1+δ≤2I+s with the corresponding δ suffices. Each case gives at least d−1 available predecessors of w outside the entire base, uniformly in a.

## A sorted test even without F1

For r≥4 and a≥2 use the following guaranteed losses on this same base. A loss n certifies at least d−n external predecessors.

* The tip and x(r−1) have loss 1. Vertices below r−1 have loss 0.
* At j≥r use max(0, c−1−j−⌊r/2⌋−[j=r]).

Sort the losses of the d requested leaves with repetitions, starting at position 0. If each loss is at most its position, Hall gives distinct representatives. This test is equivalent to the existence of a feasible loss assignment using the three estimates, by taking a request of minimum assigned loss among those whose required loss is at least a given threshold. Failure of the test alone makes no assertion about actual embeddings.

For F1 give the tips loss 1 and keep path prices up to 1. Increase every higher price by t. The distinguished source pays for loss 1, and every tip now contributes to the count of cheaper requests for a higher price. The upper bound is met under the displayed distance test. Each h is at most p−1, giving the count condition. For r≤8 and the short base cases use CompleteNine. At r=9 it also covers p≥4, and the count condition covers p<4. If no request lies below r−1, apply Tier.late when the count condition fails.

## What a remaining failure would require

One would need r≥10, 2⌊a/2⌋ and 2p both strictly greater than r+2t, a request below r−1 and an upper request violating the distance test. The sorted test must fail too.

On the separate Rich.fullFork construction choose a Notch.Best frame with Nine.LexFive. The tip has enough choices since p≥⌊(r−1)/2⌋. The estimates for ranks at most 8, ranks at least r and upper vertices imply that some requested i below r−1 has rank H between 9 and r−1 and fewer than d−1 external predecessors. For this same i there is one cut 0<q<H satisfying all three inequalities below for every prefix of n path vertices, including n≤r.

Let B consist of w and x(0), …, x(n−1). Let T count senders to x(i) in B, S those in B of rank zero or above q, and O all out-neighbors of x(i) in ranks 1 through q. Let R count the distinct ranks in O.

    2n+1 ≤ 2S+q
    2n+1 ≤ S+T+R
    2n+3 ≤ S+T+|O|

Indeed write M=c+d−2. At most c−n path vertices lie outside this prefix. Adding at most d−2 external senders bounds the full predecessor count by T+M−n and its pool count by S+M−n. Substitute in Rich.FullCert. This removes the arm length from the inequalities. These necessary conditions are not a counterexample.

## Verification

Lean 4.33.1 with locally reduced OMA statement imports. In BurrP1.Twin.Spine.Secure see choose, tip, fitLists, uniform, distance, sorted, general, localize, failed, residual, embed and embedDual. The eight AU modules compile with 42 theorem declarations including adaptations. Each passed leanchecker replay with dependencies confined to propext, Classical.choice and Quot.sound. Full local sources and logs are in Burr_L13_AU.zip. This research note carries no claim of priority or official acceptance.
