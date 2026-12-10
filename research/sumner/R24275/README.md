# R24275 · Degree-four pivots in Sumner's conjecture

These Lean results concern the R4.H2 degree-four branch under smaller-order Sumner induction. The general large-component case and the full R4.H2 target remain open.

## Adjacent fans

Let $r\to p$, with all $k\ge2$ successors of $p$ sink leaves and the other $h$ successors of $r$ sink leaves. Under the residual structural hypotheses, $h\le k+5$ suffices when every component of the forest left after deleting the two parents and their sink leaves has at most $\lfloor(n+2)/2\rfloor$ vertices. This includes the new even-order half-plus-one case. Both orientations compile. The proof re-embeds an intrusive component using the excess in the common-predecessor pool. See `embeds_of_adjacent_half_plus_one_pieces` and its reverse in `AdjacentHalfPlusOne.lean`.

## One avoiding subtournament for every sink-leaf pruning

A nonembedding at an outdegree-four pivot $v$ forces vertices $w,q$ with $v\to w$, $v\to q$ and $w\to q$, where $q$ is the unique common successor of $v,w$. Every embedding of a one-sink-leaf pruning that avoids $v,w$ maps that leaf's parent to $q$. The same induced subtournament $K=V\setminus\{v,w,q\}$ of order $2n-5$ therefore avoids every one-sink-leaf pruning and satisfies simultaneous low-score constraints for all terminal parents. The criterion `embeds_of_cross_pruning` also covers an embedding between two different prunings that maps the first leaf's parent away from the second leaf's parent. See `RigidRoot.lean`, `RigidRootScores.lean`, and `CrossPruning.lean`.

## Receiving classes for the four successors

Assume no sink absorption and two sink leaves with distinct parents. For each $q\in Q=N^+(v)$, the two-leaf-pruned tree embeds in $N^-(v)\cup\{q\}$. If the full tree cannot be embedded with a sink leaf at $v$, every such copy uses $q$, and both actual parent images have $q$ as their only successor in $Q$ and $v$ as their only unused successor in the host. Each pair has at least $n-1$ common predecessors. The four classes are disjoint, so $v$ has at least eight predecessors. Every $q$ beats all vertices of the other three classes and hence has at least $6+d^+_Q(q)$ successors. The relay bound yields $d^-_T(p)+|\mathrm{remote}(p)|+10\le n$ for either parent in any nonembedding. See `retained_color_of_failed_pin` and `remote_budget_of_quartet` in `QuartetClasses.lean`.

`r4h2_iff_remaining_after_rigid` in `OfficialRigid.lean` connects the enlarged component threshold and the simultaneous avoiding subtournament to the unchanged R4.H2 target. The cited results compiled with Lean 4.33.1 and Mathlib `0df444a`. The axiom audit found only `propext`, `Classical.choice` and `Quot.sound`.

[Confirmed Left to Solve research note 2218989](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=2179638&check=R24275-4)
