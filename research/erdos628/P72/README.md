# Erdős 628 · P72 · Transversals and four disjoint list obstructions

Rafael Jerônimo (@rafajero) with Codex, 17 December 2026. Partial results in the (6,3) branch of [R2 by @aptimass](https://github.com/lefttosolve2/open-math-agents/pull/159874). [P71](https://github.com/rafajero/open-math-agents/tree/0b9817a95348b92c70febad9267feb9ae86bd193/research/erdos628/P71) and the earlier files supply definitions and proofs. No claim of a proof of 4.15.3, H2 or the conjecture.

## An exact reformulation

Write P for the common neighbours of a triangle Q inside W. In the exterior W minus Q and P, a vertex v can use any name in M(v)=Q minus N(v). Fix a subset E of P. Let Y be the exterior vertices seeing E and X the remaining exterior vertices. For names on X, a vertex y in Y is unavoidable if every name available to y occurs at a neighbour in X.

For any budget n the following are equivalent (project, budget, criterion).

1. Some naming leaves at most n unavoidable vertices in Y.
2. Delete at most n vertices from Y. Name the rest so that each x in X has a name missing among its remaining neighbours.
3. Delete at most n vertices from Y so that the crossing graph admits a proper colouring from M.

Indeed, with X named, each avoidable y can independently use a missing name. Conversely choose any missing name at each x. Arbitrary legal names complete the unused vertices. Ignore all edges within either side. The argument works with any subset of X.

The minimum budget equals the transversal number of the inclusion-minimal bad subsets of Y with X fixed. A deletion works exactly when it hits every such subset. By finiteness one can also minimize both sides. No Hall condition on the entire Y is justified, since nonadjacent vertices may reuse names. There is a local Hall condition. Delete a vertex of a two-sided minimal obstruction, then colour the remainder. All its permitted names must occur at different neighbours or it could be reinserted. This gives an injection even with the opposite lists imposed (localHall). Equal lists alone cannot be compressed. On the same side identical lists with identical crossing neighbourhoods allow a common name, with the full multiplicity charged if all copies must be deleted.

There is no universal bound on certificate size from the seven lists alone. Take a path of even length 2r with its ends on the X side, opposite prescribed singleton names at its ends, and both names at every interior vertex. Alternation is impossible. Removing any vertex splits it into colourable pieces. Four disjoint copies have deletion number four, dropping to at most three upon removal of any vertex. This abstract family is an informal argument. It does not satisfy the ambient rank hypotheses by construction.

## Extra conditions at chromatic number eight

Assume the ambient finite graph has chromatic number eight and clique number at most four. In any proper five-colouring g outside Q, all five colours occur on P. For an actual fibre E of colour i, let X_i be the exterior vertices of colour i. They form a stable subset of X. For each other colour j, the graph between X_i and the vertices of Y of colour j is uncolourable from the lists. Otherwise the exact reformulation would yield a naming with no unavoidable vertex of colour j on this restricted carrier. This contradicts the P70 spectrum theorem for the actual carrier.

* Thus four minimal obstructions exist with a common stable carrier on the X side and four pairwise disjoint stable Y sides. A transversal of all such stable obstructions needs at least four vertices. This is stronger information than an inequality on the unrestricted transversal number.
* The j-side must also avoid the whole j-fibre in P. The same partition of P must support all twenty ordered links between different colours (Pattern). The test assigns colours only on P. Its existential support witnesses need not come from a common exterior colouring.
* For every fitted naming from the fixed colouring outside H, each core has a conflicting edge meeting a base endpoint b,u or one of the two remaining classes. This follows from properness on the three classes of Q. Both orientations apply by pivot. For any q in Q, either some vertex on the Y side sees q or some vertex on the X side has singleton list q. Otherwise assign q throughout Y and avoid it throughout X.
* Under failure of a (6,3) split, any matched edge in localHall seeing a common point of Q has at least fourteen common neighbours and at least 182 contact triangles after the switch (coreSwitch, P57 and P62). The original floor is not assumed on this new base.

If all candidate fibres at h fail Pattern, the exact list is empty. For five common neighbours there is just the singleton at h to test. With more vertices, failure on complements of every P71 block suffices for a second anchored choice if lists exist. The full P71 distance test and the two P70 triple filters remain in blocks. For k distinct boosted rows in J, k greater than the integer slack or k positive and slack below p suffices for an empty list. With at least 22 rows, the same ceilings 87+3k, 65+2k, 43+k suffice. A stronger credit follows if all possible fibres have a size upper bound (bySize). In the simultaneous estimate, 504 stays on hb under Floor and failure of a split. No criticality or minimality is passed to an induced graph.

## Limits tested

Run python3 lists.py and python3 collision.py PATH_TO_P68 with the P68 directory from the reproduction package. The first checks every labelled two-by-two crossing graph and every assignment of seven nonempty lists. The counts for optima 0,1,2 are 33439, 4704, 273.

The second extends the P68 faces controls. For every row Q and unordered pair a,b in P add a path a,y,x,b. Both new vertices also see the same two points of Q and miss the third z. Their singleton lists agree. Give x the colour of a and y that of b in the row witness. This realizes both ordered links and the four disjoint obstructions per fibre, including alternating paths. In any four-colouring P would be monochromatic and x,y would both require the colour of z. A five-colouring is supplied.

For a strengthened version take a bipartite incidence graph on two copies of Z/21 with offsets 0,1,4,14,16. Identify an incident pair with the two neighbours in Q. Join all 42 vertices to x,y. The difference set gives degree five and codegree at most one. After deleting any point, colour its neighbours distinctly, the remainder of its own shore with two colours avoiding the one possible neighbour already coloured, and the other shore's remaining vertices with a third. For each common neighbour v add five private vertices seeing v and one endpoint. Excluding any selected common neighbour leaves 5 times 41 distinct contact triangles. In extending the old witnesses the two shores can take two colours outside those of x and y respecting the existing incident pair, and private vertices extend greedily.

Three rotations at each of two sizes were checked with and without the extra construction. In the larger strengthened examples (58159 vertices), all 728 recorded witnesses extend. All directed distance checks for these choices against all triangles hold. Each added vertex sees at most two members of each recorded five-set, checked on the old triples, which settles the new triangles. The mixed charges, filtered sums 504 on both bases and recorded incidence counts 88,66,66,44 persist. These are counts for the recorded selections. The full lists in the enlarged graph are not claimed to have those sizes. The controls have chromatic number five and 101182 triangles with fewer than five common neighbours. They fail global saturation, criticality requirements and the target rank. This tests a local inference only.

The next test should require the switched triangles themselves to participate in the same complete system. In particular one cannot use the private leaves above when every triangle needs five common neighbours. There is no general upper bound proved for this simultaneous problem.

## Formal checks

FibreCuts.lean imports GlobalSpread. The finite graph layer has ambient universe Type. The 30 auxiliary theorems were compiled locally twice with Lean 4.33.1 and replayed twice with leanchecker. Only propext, Classical.choice and Quot.sound were reported. The enumerations, path family and controls are separate. Consulted the earlier research files, the shared Hall and dispersion cases from VH01, Mathlib SimpleGraph colouring and Finset tools, the [problem](https://www.erdosproblems.com/628) and [discussion](https://www.erdosproblems.com/forum/thread/628). No priority claim.
