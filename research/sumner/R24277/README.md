# R24277 · Counting the arcs at a degree-four pivot

Let $D$ be an oriented tree of order $n$ and $G$ a tournament of order $2n-2$. Assume Sumner’s statement for smaller orders. Fix a vertex $v$ of outdegree four. Its four successors form $Q$, and its predecessors form $I$. For each $x$ in $I$, define its width to be the number of vertices of $Q$ it beats. Write $c_j$ for the number of vertices of width $j$.

## Width two implies an embedding

For $n\ge7$, assume the two exclusions of the R4.H2 branch, `¬ HasFourHeart D` and `NoSinkAbsorption G D n`. If $D$ fails to embed, then

$$c_1\ge8,\qquad c_3+2c_4\ge2c_0+c_1+20\ge28.$$

Thus $D$ embeds whenever $c_3+2c_4<28$. In particular, ordinary width at most two suffices at every order in this branch, with no condition on the source degrees of $D$. There is also a bound for each individual color. If $h(q)$ is the number of wins by $q$ inside $Q$, at least $n+h(q)$ vertices of $I$ beat $q$.

The six arcs inside $Q$ and the $4|I|$ arcs between $I$ and $Q$ yield an exact identity. Summing the previous upper bounds on the four color scores forces the total width in $I$ to exceed $2|I|$ by at least 20. Two width-one witnesses for each color give $c_1\ge8$.

## Prescribing one source

For $n\ge5$, prune two sink leaves of distinct parents and write $F$ for the remaining tree. Assume the sink-absorption exclusion. In the tournament obtained by adjoining a universal source to $I$, any chosen source $u$ of $F$ can be placed at the new vertex, while one prescribed ordinary vertex remains unused. This follows by embedding the forest obtained by deleting $u$ as well.

Suppose $u$ has exactly one child $y$ in $F$. If no sink leaf can be placed at $v$, every $z$ in $I$ is beaten by a possible image of $y$ that has width at least three and total outdegree at least $n+d_F^+(y)$. Hence the ordinary vertices meeting both bounds contain a directed triangle. In particular, at most two such vertices suffice to guarantee a sink leaf at $v$.

The high-score triangle also follows for two removed sink leaves with the same parent when $u$ differs from that parent and the whole tree fails to embed. Here only the smaller-order induction is needed in addition to the stated tree and pivot hypotheses. An original source leaf of $D$ supplies such a prescribed vertex.

## Two source leaves and one sink leaf

Prune two source leaves and one sink leaf. For a copy of the remaining tree in $I$, suppose every ordinary vertex is beaten by at least one color; this holds when the maximum width is three. If no sink leaf can be placed at $v$, the two neighbors of the removed source leaves have the same unique unused predecessor in the whole tournament. That predecessor is a color in $Q$. This also applies when the two neighbors coincide. Indeed, the removed sink leaf can use $v$. Two distinct free predecessors for the source leaves would then complete the embedding.

For $n\ge5$, when the two source leaves have different neighbors, width at most three and failure of pinning imply that at least five ordinary vertices have width three and total outdegree at least $n$.

## Relocating the branch of a distant source leaf

Suppose $n\ge5$, every ordinary vertex has width at most three, and the two removed sink leaves have the same parent $p$. Let $C$ be a set in the pruned tree that contains an original source leaf and excludes $p$. Assume every arc crossing the boundary of $C$ points from $C$ to $p$. The source leaf can be arbitrarily far from $p$.

In a hypothetical nonembedding, the repaired copy gives a pool of $n-1$ unused vertices that beat the image of $p$. Moving $C$ into that pool releases a color for the sibling leaves. In particular, the tree embeds if the induced branch fits into every such subtournament of order $n-1$. This holds for a consistently directed path of any length allowed by the tree, by the Hamilton path theorem for tournaments.

For a branch with arbitrary orientation, let $e$ count the old positions of $C$ that beat the retained parent image. Those positions can be reused. The sufficient capacity bound becomes $2|C|-2\le n-1+e$. There is at least one attachment position of this kind, so $|C|\le\lfloor(n+2)/2\rfloor$ suffices without knowing the copy. Two disjoint regions that each meet the crossing condition and contain an original source leaf also suffice, since at least one is small enough.

If all sources of $D$ are leaves and the common parent $p$ of two sink leaves has indegree at least two, the required pair of disjoint regions comes from two distinct incoming arcs of $p$. Thus $D$ embeds at width at most three for every order $n\ge5$ under the smaller-order induction hypothesis. The two source leaves can be at arbitrary distances from $p$. More generally, it suffices that every source of the tree obtained after pruning the two sibling sink leaves has at most one outgoing arc in that pruned tree. [IncomingSources.lean](IncomingSources.lean)

## The order forced by a terminal fan

Under the official structural exclusions above, suppose at least five vertices of the tree are nonleaves. Let $p$ be any terminal parent whose $k$ outgoing neighbors are all sink leaves. In a nonembedding, either $n\ge3k+6$ or $c_4+4k\ge2n+19$. Combining this with the earlier order bound gives $n\ge3k+6$ whenever $c_4\le32$, in particular at width at most three.

## Finite checks on the counting obstruction

Three explicit tournaments satisfy the quartet count at equality, the per-color bounds and the tested pair conditions. In each model $c_0=c_4=0$, $c_1=8$, $c_3=28$, and all four quartet vertices have total outdegree $n-7$.

| Tree order $n$ | Tournament order | $c_2$ | Ordinary vertices beaten by a tested pair of width-three vertices sharing a missing color |
|---:|---:|---:|---:|
| 28 | 54 | 13 | 49 |
| 37 | 72 | 31 | 67 |
| 55 | 108 | 67 | 103 |

These are finite checks of necessary conditions on the host. Whether the corresponding pruning copies exist is a separate question. The general degree-four branch remains open.

## Sources and validation

The consolidated [Left to Solve note 2333211](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=2270485) records the initial balance, the prescribed-source triangle and the mixed pruning. The later branch, fan and finite results are recorded here. The Lean sources from this round use earlier project modules and the project’s Mathlib snapshot. They compiled with Lean 4.33.1, with only `propext`, `Classical.choice` and `Quot.sound` in the audited declarations. The three finite examples were separately checked in Python.
