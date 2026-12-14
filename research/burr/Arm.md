# Burr L13-N · Incoming leaves on a path with a fork

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Start with x_(c−1) → … → x₀ and xᵣ → w, with 1 ≤ r < c. Write a=c−1−r for the number of edges before the fork. Add d leaves pointing to vertices of this base. Then k=c+1+d. The host is any finite digraph of underlying chromatic number at least 2k−2. All the following conclusions include global reversal and allow extra host arcs.

## What is proved

* All d leaves can point to the fork when **a ≤ 5**, with r and d unbounded. One extra leaf can point to the fork at **any** position. More generally at chromatic number at least 2k−2+2h, the first inequality becomes a ≤ 2h+5. See [ArmBound](ArmBound.lean), Arm.embed and Arm.embedDual. The case d=0 was already covered by [Wide](Wide.md).
* For a ≥ 1 use the following weights. For each weight b actually requested, at most d−floor(b/2) leaves may request weights at least b. Under this condition all requests are realized at 2k−2. See [ArmSlots](ArmSlots.lean) and [ArmHall](ArmHall.lean), Arm.embedMixed and Arm.embedMixedDual.

| Destination | Weight |
|---|---|
| w or x₀ | r+2 |
| xⱼ, j≥1 | minimum of the two entries described below |

The first entry is r+2 for j=1, max(0,r−2) for j=r≥2 and r otherwise. The second entry is a−1 for j=r and c−j otherwise. The first entry reuses [Jump](Jump.md).

In particular, all d leaves can go to the start x_(c−1) regardless of a and r. When a=0 use [JumpSource](JumpSource.md). For a≥1, if s leaves point to the start, it suffices for every requested weight to be at most 2s+1. Thus all remaining leaves can be distributed arbitrarily among the next 2s path positions with positive index, even across the fork. This is Arm.fromSource. Arm.reduceMixed uses Arm.reduceArm to exclude both families and their reversals from the open residual of the original statement.

## Why the bounds hold

Prune opposite arcs and use Wide.longFork with m=c+d+h−2. Retain L≥1 edges above the fork, temporarily using r+1+L path vertices. Choose positive ranks strictly increasing with index, bounded by r+j at index j, with a spare outgoing tip of positive rank at most 2r+L. The initial path exists by Jump.forkTrace whenever 2r+L≤2m+2. Minimize the rank of the fork.

If j+L<K and xⱼ → x_K, then rank(xⱼ)≤r. Otherwise move the fork to xⱼ, trace r consecutive descending ranks below it, retain x_(j+1) through x_(j+L) above it and use x_K as the spare tip. This decreases the rank of the fork since j<r. See [ArmRank](ArmRank.lean).

Fix K≥1. Let t be the rank certificate of x_K, I its predecessors unmarked or ranked above t, and J those in I among x₀ through x_K. We have 2|I|+t≥2m+1. The following bounds hold simultaneously.

* |J|≤K−1 by excluding x_K and its immediate successor.
* |J|≤max(0,r−t)+L−1 by the switch. Only the L−1 positions just before the immediate successor can contribute ranks above r.
* |J|≤r+K−1−t by distinct ranks strictly below that of x_K.

Add the first two for t≤r, the last two for t>r. Hence 2|J|+t+2≤r+K+L. For L=a, removing the remaining path vertices and the tip costs at most c−1−K further places plus one for the tip unless K=r. This gives the second weight. Apply the old estimates to the same ranked path and take the minimum. Among any subset of requests, the smallest weight gives a list large enough for the whole subset. Finite Hall now supplies distinct predecessors.

For the concentrated case, U denotes the predecessors at the fork outside x₀ through xᵣ and w. Then 2|U|+2r+L≥2m+3. At the start x_(r+L) the number V of predecessors outside the entire base satisfies 2V+2r+2L≥2m+1. When 2≤a≤2h+5 take L=a−1. Now |U|≥L+d and V≥d+1. Reserve d leaves off the path first, then extend its start by one fresh predecessor. See [ArmExtend](ArmExtend.lean). At a=1 use L=1, at a=0 use JumpSource.

For d=1 and a>0 one may instead take L=2a−1, giving |U|≥2. If the nearest a upper vertices use them all, restart the interval at the second vertex pointing to the fork. It fits and frees the first one. See [ArmSlide](ArmSlide.lean).

## Limit and checks

At r=12, a=6, d=2, L=5, m=19 the abstract certificate t=5, |J|=11, |U|=6 meets equality. Ranks 6+j at indices j=0,…,17 meet the rank bounds and the incoming indices 0,…,10 respect the switch at the fork. If all five upper vertices point to it, one free predecessor remains. These numbers only obstruct this estimate. They do not exhibit a host refuting Burr. A next step is to change the upper arm using a predecessor of its penultimate vertex, freeing a second neighbor of the fork.

Run python check_arm.py for 30,268 numerical checks, including 12,194 attachment profiles. These test the arithmetic separately from the formal proof. Compile ArmRank, ArmSlide, ArmExtend, ArmBound, ArmSlots, ArmHall in order after JumpSource. Lean 4.33.1 with reduced statement imports. The 22 axiom checks use only standard Lean axioms. The reference main placeholders have no role in these proofs. Related work checked includes the public Burr boards, prior local modules, Mathlib finite Hall and arXiv 2402.19351 and 2609.18175. No claim of priority.
