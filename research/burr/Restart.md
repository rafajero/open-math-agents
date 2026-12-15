# Burr L13.4 AZ · returning arcs and the last usable shortcut

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). This extends [AY](Rebook.md) and [AX](Side.md). Credits for the OMA statement go to @LAPRAI and for [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866) to @dogaozden. The earlier work on reservations builds on [PR 290001](https://github.com/lefttosolve2/open-math-agents/pull/290001) by @zxcipo753 and [PR 287158](https://github.com/lefttosolve2/open-math-agents/pull/287158) by @rafajero.

## The result

Take a path x(c−1) → … → x(0), and x(r) → w with 3 ≤ r < c. Add p leaves pointing to path vertices and t leaves pointing to w. Repetitions are allowed. Write a = c−1−r, d = p+t, k = c+1+d and h = max(0,⌊(r−1)/2⌋−p).

**Every finite digraph whose underlying chromatic number is at least 2k−2 contains the tree and its global reversal if any of the following holds.**

* h ≤ 3, as in AY.
* a ≥ max(2t+2h−3, t+4h−9). All requests on the path are unrestricted.
* a ≥ 2t+2h−3 and each requested path index i satisfies i+t+5 ≥ r+2h or i+2t+2h−3 ≤ r+a. This includes the preceding long-arm condition since the two intervals then cover all integers.
* Every requested i ≥ r satisfies c−1−i ≤ ⌊r/2⌋+t+2. This includes the entire AY obstruction with r=2b+1, a=b+9, t=6 and requests at r+1 and c−1. More generally at a=⌊r/2⌋+t+3 it suffices to have no request at r.

In particular, a possible unresolved presentation must have h≥4 and ⌊r/2⌋+t+3 ≤ a < max(2t+2h−3, t+4h−9). This interval is finite for fixed r,p,t but its length is unbounded over the parameters.

The Lean statements [Retry.embed and Retry.embedDual](AZ/AZFull.lean) include spanning subdigraphs of the indicated shape. The copies need only preserve arcs. The host may have opposite arcs. The tests also include AY and an ordered list criterion below. See [Lane and Long](AZ/AZLane.lean) and [Near](AZ/AZNear.lean). No leaf is required at the source.

## Why the two new arguments work

**Recovering one position.** On the same choice of fork as in AU we can ask for an extra property. Whenever w points to an upper vertex of lower rank, this vertex has at most one descending high exit. The proof uses the minimality of the chosen fork and transfers the available ascending chain along the return arc. See [chooseSafe](AZ/AZChoice.lean). In the cut estimate the extra property prevents charging w twice. This saves a unit of loss above the pivot. See [armCost](AZ/AZCost.lean).

On that one path the list of available incoming neighbours outside the base has size at least d minus the following loss for each request (r≥4 and a≥2).

* At w and r−1 the loss is one. Below r−1 it is zero.
* At i≥r it is max(0,c−1−i−⌊r/2⌋−1).

A sufficient condition is that each loss is at most the number of strictly cheaper requests. This is [Rebate.sorted](AZ/AZSorted.lean) together with fitLists. If the source receives a leaf, its loss is zero, so all t requests to w have a cheaper request. Under Near, each larger loss is at most t+1. An unrequested source can be pruned into one extra leaf at its successor. The small cases use the earlier Chord lemma.

**Choosing the last shortcut.** Start outside the previous easy cases, with h≥4, t>0 and a requested source. Use the reoptimized path of AY with cap 2r+1. If the embedding fails, the original path has a set S of at least c−h positions sending to w. Write L=h−3. The first shift is at most t+h. A later shortcut may use a gap of up to t+h+L. Only one shortcut is kept at a time.

A restart is an arc from position y to x on the extended original path, with r≤x<c−1. The gap g=y−x−1 must contain t senders to w and satisfy the bound above. For every i>x require that S contains at most i+1+t+L senders through position i+g. Restore the **original** prefix through x, take the shortcut, and continue from y. The prefix estimates of AY survive this replacement, including below the pivot. For the remaining positions, an interval of later positions forbidden to point back reduces the loss. See [slots](AZ/AZBand.lean), [passGap](AZ/AZPass.lean) and [finish](AZ/AZFinish.lean).

Consider a remaining request i at shift s, initially from AY or subsequently s=g. If r+s≤i+2(t+1), the direct estimate suffices. Otherwise the interval condition ensures that t more senders remain after K=i+s. Initially use the AY witness. Subsequently use the prefix count in the restart definition. Stop at the t-th such sender M. Then M≤K+t+h and through any z≥M there are at most K+1+t+z−M senders. See [stop](AZ/AZCount.lean). An arc back to K from any position M+1 through M+L+1 would therefore qualify as a new restart. In the absence of such an arc all L+1 positions can be deducted. They suffice for the required rank bound. See [pay](AZ/AZGate.lean).

Choose a restart with **maximal landing index** if any exists. Each remaining request is strictly beyond that index, so the alternative restart is impossible. The list estimates now give the embedding. Hence under the assumption of failure there are no restarts. The initial shifted path is then covered by the same forbidden-interval argument, using AY for low unprotected ranks. See [last](AZ/AZLast.lean), [beginCost and useBand](AZ/AZStart.lean) and [main](AZ/AZMain.lean). Finally crop an unrequested source as before. This step decreases a by one and reduces positive h by one.

## Checks and remaining problem

All 14,191 previously sampled profiles now satisfy a sufficient test. The 13 missed profiles at r+1 follow from Near. The other 11 follow from Retry.second, which permits r=2b+1, a=r+5, p=3, t=1 and all nonsource path requests at indices ≤r+7. In a further 944 profiles, 904 pass the implemented tests. These [integer checks](AZ/check_AZ.py) concern sufficient conditions only. They do not sample hosts or measure a proportion of F4.

[Retry.outside](AZ/AZLimit.lean) proves that for b≥13, r=2b+1, a=b+9, t=6, p=2, one request at the pivot r suffices to violate the combined predicate Covered for this presentation. For instance take the other request at the source. The loss at r is eight and at most seven requests can be cheaper. The previous AY test also fails at shift b+4. This is an obstruction to the test. Whether one can retain an extra incoming neighbour at the pivot by changing the continuation is a separate question. F4 in full, R1.H2 and Burr's conjecture are unresolved here.

The 27 declarations in 15 modules were compiled with Lean 4.33.1 and Mathlib v4.33.1. See the [signatures](AZ/audit_AZ.txt), [axioms](AZ/axiomas_AZ.csv) and [kernel replay](AZ/kernel_AZ.txt). Only standard axioms occur.
