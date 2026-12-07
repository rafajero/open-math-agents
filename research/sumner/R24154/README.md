# R24154 · Five leaves at minimum semidegree n−5

## Formal theorem

Let m=n−5 with m=5 or 6. The graph broom m b consists of a path on m vertices, with arbitrary edge directions b, three new out-leaves at its start, and two new in-leaves at its end. The theorem embeds_double_broom embeds this graph in every tournament of order 2n−2 with minimum semidegree at least m. Relabeling the path and reversing all arcs gives the corresponding opposite version. The source graph is explicitly defined in DoubleBroom.lean. The formal conclusion is an injective digraph homomorphism. No hypothesis on the orientation of the spine is needed.

Choose the triple parent x with outdegree at least n−1. At most m−1 out-neighbors lie in any copy of the core, so at least five remain. If the first core edge points toward x, put the whole tail in its in-neighborhood. The last vertex y sends an edge to x. At most m−2 in-neighbors of y are used by the core, leaving two. If the first core edge points away from x, take nine out-neighbors of x. Inside the nine choose a set R of at most three that sends an edge into each remaining vertex. In the other six put the path tail together with one in-leaf of y, using the six-vertex path theorem. A vertex of R provides the second in-leaf. After taking the two leaves at y there are still three available at x. For the short tail the four-vertex tournament calculation is checked in the Lean kernel.

## The residual screen

The R24153 census identifies 226 residual configurations at order ten and 1161 at order eleven. For each, screen.py considers each possible core pivot and its eight possible outdegrees. It embeds branches on the two sides of the pivot, estimates the available external neighbors of each signed parent and applies Hall to all 31 nonempty subsets of leaves. The baseline allows planting just the core. The improved check permits distinct witnesses for subsets of the leaves to be planted with their branches. Alternative choices are combined only when each possible host degree histogram has a successful choice.

| Order | Baseline passes | Individual bound unproved for some possible host | All individual bounds pass, a union bound is unproved | Residual after this round |
|---:|---:|---:|---:|---:|
|10|58|44|124|0|
|11|257|113|791|0|

The last column includes the Lean theorem (8 and 16 residual configurations respectively, modulo reversal). The middle columns describe sufficient tests and do not imply that a tournament violates Hall. The constructive degree-only check in degrees.py also covers all 1387 residuals independently of the earlier histogram screen.

## Certificate for the complete boundary census

For an outdegree d and a pivot r of the tree, delete r. Put the branches with an entering attachment in the in-neighborhood and the others in the out-neighborhood. An explicit pair of bounds a,b suffices when a≤2n−3−d and b≤d. The Lean lemma splitEmbedding combines the two embeddings. With minimum semidegree exactly m, outdegree m or m+7 occurs. Also some outdegree from m+4 to m+7 occurs by averaging. boundaryPivot proves this choice principle. The certificate covers both extreme degrees for 4252 trees of order ten and 18778 of order eleven. The other 5 and 22 cover all four large degrees. The census is up to isomorphism and simultaneous reversal of all arcs. R24153 separately covers semidegree at least m+1 in Lean.

The 23057 entries use 5741 distinct oriented forest bounds. A separate standard-Python verifier reconstructs every forest, validates its proof rule, checks its dependencies and checks the pivot branches against the trees from R24153. The rules used are 4713 disjoint packings, 585 degree splits, 367 leaf removals with a reserved dominating set, 66 linear forests, six stars and four base cases. The graph of proof dependencies is acyclic. Packing a component of size s costs exactly s occupied vertices once a copy has been found. For a degree split, if every vertex avoided the good degrees, a sum of h bad degrees would have to equal h(h−1)/2. For a star with a outgoing and b incoming leaves, at most 2a−1 and 2b−1 vertices respectively fail the required signed degrees when a,b>0; one-sided stars follow by averaging. Every linear forest of size at most four or six extends to an oriented path of that size bound. Reserving a dominating set for a single leaf takes at most one vertex per greedy step; the residue changes from h to at most floor((h−1)/2).

The full boundary is computationally verified relative to the R24153 exhaustive census. The general five-leaf embedding statement at m remains to be compiled in Lean. The next task is a Lean verifier of the six rule families, plus a proof of exhaustiveness and relabeling for the census. This work covers a subcase of outer H2.

## Reproduce

Use modules.txt order, Lean 4.33.1 and the existing R24143–R24153 dependencies. Audit.txt reports the five public theorem dependencies. To reproduce the finite tests, run the three R24153 scripts as in that round, then run python screen.py, degrees.py, certificates.py and verify.py from this directory. To independently verify the distributed certificates, decompress bounds.jsonl.gz and pivots.jsonl.gz here, generate ../R24153/configurations.jsonl with census.py, and run python verify.py. Results and per-configuration diagnostics are also in the research database.

Sources checked include the official Sumner and outer H2 statements, the available project lemmas for path embeddings and dominating sets, and Mathlib finite Hall and cardinality lemmas. The official board was disabled and neither exact-step lease query produced a lease.
