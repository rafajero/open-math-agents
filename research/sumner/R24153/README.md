# R24153 · Five leaves at orders ten and eleven

For n in {10,11}, embeds_five_strong embeds every oriented tree of order n with five leaves into every tournament of order 2n−2 of minimum semidegree at least n−4. No hypothesis on the leaf parents is needed. close_outer_H2_five_strong proves that ResidualFiveBoundary implies the official outer H2, preserving its structural assumptions. The remainder allows five leaves with semidegree below n−4, or arbitrary permitted leaf count with semidegree below n−5. At the original threshold this leaves exactly n−5 for five leaves.

The Hall tests use a leaf's parent together with the direction of its incident edge. With the stronger degree bound a repeated signed parent permits pinning a largest fiber. A remaining obstruction with three leaves forces a tight opposite-sign pair which can be avoided by the earlier matching lemma. With all signed parents distinct, a Hall failure needs at least four leaves. The proof chooses a path through two parents of the same sign and embeds it in vertices with sufficient signed degree, or uses a sparse degree class to place the whole core. The budget lemma counts the core edges that cannot consume a leaf candidate and bounds internal incidences among parents of each sign.

At minimum semidegree n−5, Profiles.lean gives 24 signed statements, covering 12 of 32 realizable multiplicity profiles up to global reversal. For the rest the following separate computational screen enumerates core orientations and leaf assignments modulo isomorphism and simultaneous reversal. Counts are configurations, not different tournaments.

| n | Total | Anchor | Matching | Further path/whole-core tests | Further score tests | Unresolved |
|--:|--:|--:|--:|--:|--:|--:|
|10|4257|1563|262|2170|36|226|
|11|18800|5271|925|11252|191|1161|

Reproduce with Python 3 and NetworkX by running census.py, paths.py, then scores.py in this directory. Each stage reads the JSON lines from the prior stage. Scores range over all count vectors of the required length and total degree. The stronger theorem discharges those with neither signed degree attaining n−5. Connected subtrees use the path bound on six vertices, the 3s−3 bound for general trees, or the 2s−2 bound for a star. For a mixed star requiring a outgoing and b incoming edges, at most 2a−1 vertices have insufficient outdegree and at most 2b−1 insufficient indegree, by internal arc counting. For a one-sided star use the mean degree. A copy of a connected subtree extends greedily inside the host using its minimum semidegree. The score screen is a Python calculation; kernel checks cover the listed Lean statements.

One residual for each order is a path core with two arms directed away from one internal vertex. Two leaves enter one endpoint and three leave the other. The first failed score vectors in ascending outdegree from n−5 to n+2 are (0,0,0,12,5,0,0,1) and (0,0,0,13,6,0,0,1). They indicate insufficiency of the sufficient tests. Next try choosing the two endpoints simultaneously with enough external neighbors for Hall on the double, the triple and their union.

Lean 4.33.1. Compile in modules.txt order with earlier Sumner rounds on LEAN_PATH. Audit.txt lists the axioms for every public theorem in this round. Source checks included the project's outer H2 reduction, the parent problem, the existing fork and Mathlib Hall machinery. Left to Solve returned a degraded board and no lease for this step.
