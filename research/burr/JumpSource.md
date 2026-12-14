# Burr L13-M · addendum on a fork at the source

For every r≥1 and d≥0 consider a directed path xᵣ → … → x₀ with one more arc xᵣ → w and d extra leaves pointing to xᵣ. Put k=r+2+d. Every finite digraph of underlying chromatic number at least 2k−2 contains this tree and its global reversal. There is no restriction on the path length or the number of leaves. This also covers a path with a single step above the fork and all extra leaves at the fork, by counting the first vertex as one more incoming leaf.

[JumpSource.lean](JumpSource.lean) proves this as JumpSource.embed and embedDual. It treats a boundary case for which [Jump](Jump.md) has no path segment to shift. It extends the one-outgoing-leaf source result at r=2 to arbitrary r. The positions of the leaves and the fork are still hypotheses. JumpSource.reduceSource only proves a conditional reduction of the full conjecture.

## Proof

Prune to an orientation and put m=r+d−1. Use Wide.longFork and Jump.forkTrace to get a path of r+1 vertices with strictly decreasing positive ranks starting at rank 2r, together with a spare successor of its start. Among all such paths whose start has rank at most 2r, minimize its rank. The spare successor can have any rank.

Let x be the start and B the r+2 base vertices. No predecessor of x on the path has rank above r. Indeed any such predecessor y has rank strictly below that of x. Following immediate rank steps gives a fresh path of r edges from y. The arc y → x provides a spare successor, since x has higher rank than every vertex of that new path. This contradicts minimality of the rank of x.

Let t be a certificate for x and I the predecessors of x in the rank pool, so 2|I|+t≥2m+1. Put J=I∩B. The spare vertex cannot point back to x. Every member of J therefore has a distinct path rank in (t,r]. Thus |J|≤max(0,r−t). Also |J|≤r−1, since neither the source nor its immediate successor can contribute. For t=0 use this latter bound. For 1≤t≤r use the interval. For t>r use J empty and t<rank(x)≤2r. In every case 2|J|+t≤2r−1, so |I outside B|≥d. Attach the leaves injectively.

The argument relies on the ability to use the old source as a free tip. If an incoming arm of length two or more must also be embedded, the old source might be needed for that arm. This step requires an additional argument for an internal fork.

Lean 4.33.1, reduced imports of the official statements. Compile after JumpBound. The five axiom checks give only propext, Classical.choice and Quot.sound. Related local results checked include Wide, Jump, Third and ExitSource. No claim of priority.
