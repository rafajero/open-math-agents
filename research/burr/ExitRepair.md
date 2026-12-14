# Burr L13.4 · a split two edges from the end and repairs on longer paths

## Unconditional case

For $d,b\ge0$ take a directed path $y\to x\to z$. Add $d$ leaves pointing into $y$ and $b$ leaves pointing out of $y$. All leaves are distinct and outside the path. Put $k=3+d+b$. Every finite digraph with underlying chromatic number at least $2k-2$ contains this tree and its global reversal. [ExitSource.lean](ExitSource.lean) formalizes the claim as shortEmbed and shortDual using a bijective reindexing of the target.

Prune to an orientation. Let $H$ be the vertices of indegree at least $d+1$, let $B$ be those in $H$ with outdegree at most $b$, and let (C=H\setminus B). An arc $y\to x$ inside $C$ is enough. If $y$ has at least $b+2$ successors, any successor $z$ of $x$ works, leaving at least $b$ choices at $y$ after deleting $x,z$. Otherwise, $y$ has exactly $b+1$ successors, so $x$ has a successor $z$ outside the $b$-element set (N^+$y$\setminus\{x\}). The orientation prohibits $z=y$ or $z=x$. Among the $d+1$ predecessors of $y$, only $z$ can be used in the path or by the outgoing leaves. At least $d$ remain.

If there is no suitable arc, $C$ is independent. The subgraph on $B$ is $2b+1$-colorable by its outdegree bound. The complement of $H$ is $2d+1$-colorable by its indegree bound. Separate palettes color the entire graph with $2d+2b+3=2k-3$ colors, a contradiction.

## Arbitrary length with one outgoing leaf

[ExitRepair.lean](ExitRepair.lean) starts with a directed $c$-vertex path $p$ having at least $d+1$ external predecessors at each position. Such a path is available by the earlier stocked theorem at Burr's bound for $k=c+d+1$.

* **Sink.** Extend the path by one vertex at the sink and use that vertex as the outgoing leaf. The longer stocked path has enough room for the incoming leaves.
* **Rotation.** If the path closes to a cycle and any cycle vertex points outside the cycle, rotate to put that vertex at the prescribed position. All incoming reserves survive because the set of spine vertices is preserved.
* **Replacement.** Replace the vertex at the prescribed position by an external predecessor $w$ of that vertex. The old vertex serves as the outgoing leaf. The replacement must preserve both path edges at the position, where present. It needs only as many predecessors off the enlarged set as there are incoming requests at that position. Other vertices lose at most one external predecessor. Apply Hall.
* **Local degree.** At position $i$ indexed from the sink, outdegree greater than $i$ suffices if there is no arc to a path vertex of index greater than $i+1$. The neighbor at $i+1$ points in the opposite direction.

These conditions give alternative extensions. A path can fail all the applicable local tests. For example, the bottom $c$ vertices of a transitive tournament can have uniform incoming reserves. They have no arcs out to other vertices, the path does not close, and no external replacement can receive the preceding arc at an internal position. The new coloring argument bypasses these requirements for the short source shape.

## Verification and boundary

Lean 4.33.1, ten declarations checked with #print axioms. All depend on standard axioms only. Compile ExitRepair after FreeExit and then ExitSource. The code reuses the Hall theorem in Mathlib, biPaint and cheap from MixedPaint, the rank construction and turnEdge. The reference checks covered the visible Burr boards and the papers [2402.19351](https://arxiv.org/abs/2402.19351) and [2609.18175](https://arxiv.org/abs/2609.18175).

Run python verify_exit_source.py to reproduce 2,160 checks of injective copies, half on tournaments and half on orientations of cliques joined to a cycle of length 5. Here $d=0,\ldots,8$ and $b=1,\ldots,6$. Both host families have chromatic number $2k-2$.

The arbitrary-position target remains open. In particular, the short source result does not cover incoming requests at $x,z$ or a spine vertex before $y$. A next target is to permit incoming leaves at the middle or sink while retaining the argument via the two vertices in $C$.
