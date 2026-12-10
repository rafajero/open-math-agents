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

The general case with many vertices of width three or four remains open. These auxiliary results build on the per-color bounds of R24272 and the quartet classes of R24275. The current proofs in `QuartetBalance`, `PrescribedCut` and `HighTriangle` compiled in Lean 4.33.1. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
