# Two forks at the seventh position · external prefixes

BURR-P02.1.4-L13-BS · 15 December 2026 · Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. First of two passes. Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), building on [BR](SeventhPivot.md). The tree has a spine x(c) → ... → x(0), two distinct positions i,j in 1 through min(7,c), an extra arc from each position to its own tip, and b private leaves pointing to the tips, at least one on each. Write k=c+b+3 and D=k−4. No extra leaves on the spine.

## Result at the original threshold

Suppose the underlying graph has chromatic number at least 2k−2. Reverse the arcs and prune each digon to one arc while keeping every adjacency. Let P consist of vertices of total degree at least 2D+5 and outdegree at most D. [nextScreen and forcesMore](BS/BSFinal.lean) prove that any one of the following suffices for an embedding.

* P has at most 2D vertices.
* At most D vertices in P have outdegree D.
* Every vertex in P has fewer than D successors inside P.

If the copy is absent, the chromatic number is exactly 2k−2. Each pruned orientation then has a block U in P of at least 2D+1 vertices. At least D+1 of them have outdegree D. Some x in U has internal indegree D−1 and internal outdegree D. The block must fail a specified path extension test at each point of internal indegree D−1. In particular balanced blocks cannot obstruct this construction, whatever their order. The bound concerns a block returned by the new coloring argument. A numerical block alone need not give the external prefixes.

## Construction

1. As in BO, reserve F of expanding parents. Each has at least D+1 outgoing arcs. For the low chromatic branch of F, change the path rank credit to 7 if two or more arcs come from F, otherwise keep the actual number. The full path works by Hall. In the obstruction U of rank zero, the usual degree bound gives internal indegree at least D−1. At equality all six units of extra color availability must be used. There is a predecessor of rank 6 if F contributes nothing, or of rank 5 if F contributes one. [access](BS/BSRank.lean) traces an external prefix of n=6 or n=5 vertices disjoint from both F and U. Each of its points has at least two choices in F.
2. Continue with c−n points inside U, starting at x. A parent z in U for position 7 must avoid that tail. It only needs b+c−n internal successors to retain b free choices. For the earlier position, use F, including the one available choice at x when n=5. [mixedPair](BS/BSMixed.lean) and [joinPair](BS/BSJoin.lean) match the tips, allocate the private leaves and restore position 0.
3. [Split by internal imbalance](BS/BSRoute.lean). With internal indegree at least D everywhere the previous regular case applies. If every vertex is balanced, greedily take the tail from a vertex of indegree D−1 and pick z afterwards. Otherwise fix an x of positive imbalance. Its internal indegree is D−1 and its internal outdegree is D.
4. Assume the order is at most 2D. Call z poor if its internal outdegree is below D−4. The sum of all deficits is at most the order. At most one fifth are poor. For n=6 a nonpoor predecessor of x exists. For n=5 some nonpoor z distinct from x shares four or more successors with x. Otherwise count arcs into the D successors of x. Multiplying by five, the lower bound is 5D(D−1). The upper bound is 5D+15(2D−1)+2D(D−8), strictly smaller for D≥8. See [commonFour](BS/BSCost.lean).
5. After removing x and z, the internal indegree is at least D−3. For a required positive remaining length up to D−3, take a maximal set of starts with simple directed paths of that many vertices within the set. A long cycle gives nonemptiness. Closure under adding predecessors forces at least 2D−5 starts by asymmetry. At most three remaining vertices are lost, so a required successor survives. The one-vertex tail is immediate. See [startSet](BS/BSStart.lean), [avoidPair](BS/BSClose.lean), [withTail](BS/BSTail.lean) and [narrow](BS/BSNarrow.lean).

## Audit and limits

Lean 4.33.1, Mathlib v4.33.1, 10 modules, [27 axiom reports](BS/axiomas_BS.csv), [signatures](BS/audit_BS.txt) and [kernel replay](BS/kernel_BS.txt). Dependencies are limited to propext, Classical.choice and Quot.sound. Run the [independent checks](BS/check_BS.py) with a CSV output path. These checks illustrate the construction. They do not certify all hosts.

At larger order the lower bound of 2D−5 on continuation vertices need not retain any of the four common successors by cardinality alone. Next examine the supply of parents across several possible starts. The six pairs involving 7 remain open in general at the original threshold.

Sources checked include the OMA statement and R1/R3 branches, BO and BR modules, the shared project catalog, Mathlib finite Hall and finite sums, and the [general subquadratic bound](https://arxiv.org/abs/2402.19351). No priority claim.
