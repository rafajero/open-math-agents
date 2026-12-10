# R24276 · Two sink leaves at a degree-four pivot

Let $D$ be an oriented tree of order $n ≥ 4$, and let $G$ be a tournament on $2n-2$ vertices. Assume Sumner's embedding statement for all smaller orders. Fix $v$ with four outgoing neighbors. Write $Q$ for these four neighbors and $I$ for the incoming neighbors of $v$. Call the members of $Q$ colors.

## A virtual source gives a sufficient condition

Remove two sink leaves with distinct parents from $D$, obtaining $F$. Assume the sink-absorption exclusion from R4.H2. If every source of $F$ has outdegree at most $t$, each member of $I$ beats at most $d$ colors, and $td ≤ 2$, then $D$ embeds in $G$ with a sink leaf at $v$. This applies at arbitrary order under the stated induction hypothesis.

Give $I$ an extra vertex that sends an arc to every member of $I$. This tournament has the size required by induction for $F$. If no sink leaf can be placed at $v$, the virtual vertex must be used. Its preimage is a source of $F$. Among the colors, at most one can replace it while preserving its outgoing tree arcs. The actual images of its children must therefore beat at least three colors between them. Their number of colors is at most (td), giving the criterion above.

## Two deletions of the host

In a counterexample with a sink leaf, $Q$ contains a directed triangle $a → b → c → a$, where the only wins of $a$ and $b$ within $Q$ are against $b$ and $c$, respectively. Delete ${v,a,b}$ or ${v,b,c}$. Each resulting tournament of order $2n-5$ simultaneously avoids every tree obtained by pruning one sink leaf. Their intersection, of order $2n-6$, admits every two-sink-leaf pruning. In every such copy, even for sibling leaves, the fourth color is occupied and both parent images beat it. The only unused successor of either parent is $v$.

## Additional results recorded in this fork

The bound $td ≤ 3$ suffices for distinct parents if every source in the pruned tree $F$ is itself a parent of one of the removed leaves or sends an arc directly to such a parent. Under the sink-absorption exclusion, the conclusion still places a sink leaf at $v$. For sibling leaves, suppose their common parent retains an incoming arc in $F$ and every source of $F$ sends an arc directly to that parent. The same bound $td ≤ 3$ implies that $D$ embeds in $G$. This sibling result requires only the smaller-order induction and the stated degree and tree hypotheses.

There is also a sufficient condition that uses no color-width bound. Put $m=n-2$. If a pruning $F$ of two sink leaves embeds in every tournament of order $2m-3$, then $D$ embeds in every host of order $2n-2$ with an outdegree-four pivot, under the smaller-order induction hypothesis. The parents may coincide. The incoming neighbors of the pivot form a tournament of order $2m-3$. A copy of $F$ there would avoid all four colors, contrary to the forced fourth color in a counterexample.

One application uses the published arborescence bound of François Dross and Frédéric Havet. An arborescence of order $m$ with $\ell$ leaves embeds in every tournament of order $m+\ell-1$. For $\ell ≤ m-2$, this is at most $2m-3$, so the pruning criterion applies. The transfer from unavoidability to the original embedding is verified in Lean. The arborescence bound in this application is a bibliographic input. [Dross and Havet, *On the unavoidability of oriented trees*](https://arxiv.org/abs/1812.05167)

The general degree-four case remains open. The auxiliary statements `two_rigid_deletions`, `counterexample_forces_double_lock`, `VirtualSource.obstruction`, `pins_of_source_width`, `pins_of_sources_at_or_before_parents`, `embeds_of_sibling_sources_feeding_parent` and `embeds_of_double_pruning_unavoidable` compiled in Lean 4.33.1. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

The consolidated Left to Solve research note records the initial product bound and the two host deletions. The additions above are recorded here in the fork. [Left to Solve note 2270485](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=2218989)
