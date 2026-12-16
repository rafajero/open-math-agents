# Multiple forks at the seventh pivot

BURR-P02.1.4-L13-BR · Rafael Jerônimo de Lima e Silva (@rafajero) with Codex · 15 December 2026. Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). No resolution of the whole hypothesis or of the unrestricted seventh pivot at the Burr threshold.

## Shape and bounds

Use the [previous notation](SeveralForks.md) with C=c+1. On the directed spine x(c) → … → x(0), attach t positive loads at distinct positions from 1 through c. A load at i consists of x(i) → w and one or more private leaves pointing into w. Write b for the total number of private leaves, k=c+1+t+b. Host arcs besides those of the copy are allowed. The Lean predicate Window includes any spanning subdigraph of this pattern.

For any integer s ≥ 0 and underlying chromatic number χ ≥ 2k−2+s, there is a copy whenever all positions are at most

* floor(3t/2)+2+s for t ≥ 1, or
* 6+s for t=2.

Thus all 21 pairs up to 7, including the six new ones, work at 2k−1. No optimality of that extra color is claimed. [uniform and extra](BR/BRResult.lean) apply to arbitrary finite digraphs. For positions up to 7 and two tips, the next results work directly at 2k−2.

## Test at the original threshold

Reverse the host and keep one direction of each digon, without changing the underlying graph. All degrees below are in this asymmetric orientation A. Put D=k−4=b+c−1. Use the vertices with total degree at least 2D+5 and outdegree at most D as a pool. Call the ones of outdegree exactly D the exact level, and the others the lower level. A single successful choice of orientation suffices.

[Seven.positionSeven](BR/BRSharp.lean) proves the copy exists if **any** one of these tests succeeds.

1. The pool has fewer than 2D points.
2. The exact level has fewer than D points.
3. Every vertex of the exact level receives fewer than min(b−2,c−3) arcs from the lower level.

The third test gives no gain for b=2. For every missing copy, [remaining](BR/BRSharp.lean) forces χ=2k−2 and in **each** such orientation a nonempty U inside the pool with the following properties. Let X be the exact level in U, i(x) the indegree in U, o(x) the outdegree in the whole orientation, and u(x) the outdegree in U.

* #U ≥ 2D and 2#X ≥ #U.
* i(x)+o(x) ≥ 2D−1 throughout U.
* Twice the sum of D−o(x), plus the number of arcs leaving U, is at most #U.
* Each nonempty subset of X has a vertex of internal indegree strictly below max(c+1,b+2). Some x in X receives at least min(b−2,c−3) arcs from U outside X.

These are necessary conditions. They do not characterize counterexamples.

## Argument

**Color accounting.** [palette and account](BR/BRRank.lean) adapt the previous path rank construction to an arbitrary number of colors and retain the actual outdegree. Reserve F for parents with expansion threshold b+c−1. In the high chromatic case on F, [inside](BR/BRInner.lean) uses the simultaneous incoming bounds with the s extra colors. Otherwise a path of c points with rank target j supplies the parents by Hall, or a nonempty U outside F satisfies i(x)+o(x)+j ≥ 2k−2+s. For general t use j=floor(3t/2)+2+s. The output bound outside F and counting the internal arcs exclude the obstruction. For t=2 use j=6+s. Here equality forces the old balanced case and the previous exchange finishes. See [several](BR/BRMany.lean) and [widened](BR/BRStage.lean).

**The extra step.** Now put t=2 and j=7+s. The bound drops by one. Summing the new pointwise cost and using equality of the sums of internal indegrees and outdegrees yields the [deficit inequality](BR/BRLedger.lean). In particular at least half of U must have full output D.

**Placing both parents.** The following [independent sufficient condition](BR/BRFree.lean) works for any two distinct positions. Suppose a nonempty set S has internal indegree at least max(c+1,b+2), global outdegree exactly D and global indegree at least c+b+2. Only the indegree needs a large internal lower bound. Choose a directed tail B of c−1 points in S. Among vertices of S outside B sending to every member of B, take one with minimum indegree within that class as the first vertex x. If there is no such vertex, take any fresh predecessor of the tail's first point. Let P be the new path.

For a parent to be usable, it suffices to send to its pivot while missing some point of P. Such a parent still has at least b successors off P. If at most one outside vertex sends to every point of P, discarding it leaves one valid choice at every pivot and two at any nonfinal pivot. Otherwise the minimum indegree in the common class is at least two. Asymmetry gives at least two members other than x not sending to x, suitable for every point of B. For x itself there are at most b incoming arcs from the class at the chosen minimum, and none from B. Two choices remain. [anchor](BR/BRAnchor.lean) and [matchPair](BR/BRPick.lean) cover both cases. Two applications of Hall give distinct parents and private leaves. Finally restore x(0) from its available predecessors. Applying this to subsets of X gives the last condition in [Residual](BR/BRResidual.lean).

**Excluding order 2D−1.** The first count gives only 2D−1. At equality, asymmetry and the indegree bound force a regular tournament of internal semidegree D−1, with global outdegree D. For b ≥ 3 and c ≥ 6 the preceding construction works immediately. For b=2, each vertex has c incoming neighbors in U. Take x and an arc z → y among those neighbors. Use x and all its incoming neighbors except y. No outside vertex of U dominates this c-set. The omitted y misses z, and all others miss x. Order the set as a directed path by the existing chromatic path theorem. There is at least one parent choice everywhere and at least two at the earlier pivot, with the necessary missed point. This proves the strict improvement in [smallest, dominates, tourPath](BR/BRTour.lean) and [discharge, excludeSmall, strict](BR/BRStrict.lean).

## Checks and remaining difficulty

Lean 4.33.1, selective Mathlib imports, [13 modules](BR/new_BR.txt), [35 axiom checks](BR/axiomas_BR.csv), [kernel replay](BR/kernel_BR.txt) and [signatures](BR/audit_BR.txt). Only propext, Classical.choice and Quot.sound were used. Run python3 BR/check_BR.py results.csv. The 900 arithmetic profiles are separate from the 2,664 copy checks.

At order 2D the numerical restrictions can coexist with a copy. Take vertices 0 through 2D−1 in the cyclic tournament of order 2D+1, deleting its final point. Add six vertices sending to all of U, ordered transitively. Then X is the first D points and transitive. The deficit inequality is tight. The orientation is a tournament of order 2k−2, and the six exterior points already supply both parents. The script checks 2,592 such embeddings with 7 ≤ c ≤ 18, 2 ≤ b ≤ 9, all positive splits and all six new pairs. It also checks 72 embeddings at the discarded odd order with b=2. The next target is to exploit the external predecessors together with the internal choices when the deficit inequality is tight. Numerical conditions alone lose information about the available parents.

Sources consulted include the [OMA problem](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs), [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866), [R3](https://github.com/lefttosolve2/open-math-agents/pull/287158), the earlier BO and BQ files, the project library and Mathlib finite Hall, cardinalities and coloring. General context includes [the subquadratic bound](https://arxiv.org/abs/2402.19351) and [the near-linear bound](https://arxiv.org/abs/2609.18175). No priority claim.
