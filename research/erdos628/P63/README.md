# Erdős 628 · P63 · Changing the base edge

Partial progress on 4.15.3, R2.H2, by Rafael Jerônimo (@rafajero) with Codex. Credits to @aptimass (R2), @yuka30240 (R3), @rautej1 (ReviewChain and colouring). See [the preceding step](https://github.com/rafajero/open-math-agents/commit/e1c0e96cd6ad0b66201de98bfeedfdd90330799f). The conjecture and this subproblem remain open.

Assume χ(W)=8, ω(W)≤4, and no split into induced subgraphs of chromatic numbers at least 6 and 3. Fix an edge K on a triangle, put R=Γ(K), r=|R|, Y=W−K−R, delete u in R and properly 5-colour W−K−u by f. For each triangle T fix one 5-colouring of W−T and five common neighbours of T of distinct colours, once for all domains.

## Recovering collapsed partitions

A contact is T={a,x,y}, with a in K, x in R−u and y in Y. For any representative z, the new edge {a,z} has x and y as common neighbours. All four faces of the resulting 4-clique have at least four external common neighbours apiece, in pairwise disjoint sets, besides the opposite corner.

Let X consist of three f-classes in W−K−u. Let D=W−K−X. Suppose m≥3 contacts outside D share an edge, the same unlabelled partition on D and the same four visible blocks of representatives, losing at most one representative each. Each has its own private z outside D. The varying leaves are independent, using the colouring for a third contact. The new triangles Q={x,y,z} meet K in no vertex and have exactly a as a common neighbour in K. Since X is 3-colourable, at most one representative of each Q is outside D. The rotated triangles differ by at least two vertices in each direction. The distance bound from P61 now forces m distinct new partitions on the very same D, each different from the initial one. If χ(D)=3, a minimum colouring adds one more, hence p₅(D)≥m+2. See TurnLift and TurnReturn. The argument is per group. No disjointness between groups is assumed.

## From 494 to 504

Minimize r over edges on triangles. For each of 20 ordered pairs i≠j, let Z be u together with the other three classes. Let bᵢⱼ count distinct triangles equal to the set of vertices in W seeing all five colours under some proper 5-colouring of Z. P62 bounds their sum below by 2C+E, where C counts contacts and E counts oriented edges within Y whose endpoints share a neighbour in K.

At r=14, the link on R has degrees 5 and 6. A degree-five vertex has a nonadjacent degree-five vertex. By P59 some degree-five vertex has at least three degree-five neighbours. Parity gives at least six degree-five vertices. At least five survive deletion of u and each contributes at least eight contacts on each side instead of seven, since the edge through that vertex and the chosen endpoint has at least 14 common neighbours. Thus C≥192 and C+E≥312. For r=15 through 18 use C≥14(r−1) and C+E≥(r−1)(52−2r). For r≥19 use E≥14.

Consequently the sum is at least 504, for every u and f on the same minimizing edge. Some Z has χ=4 and at least 26 different exact blocked sets, hence p₅(Z)≥p₄(Z)+26≥27. This eliminates scores 494 through 503. A general upper bound is missing. The numerical improvement comes from re-counting contacts on both sides, independently of the assumption of a large collision group. See TurnMass and TurnScore.

## 44 triangles and simultaneous criticality

For any edge on a triangle at least 192 contacts exist. For at least 98 of them u is not a common neighbour. Keeping the representatives other than u gives at least 4·192+98=866 pairs (T,z). At most two produce the same Q, since the ordered pair (x,y) lies in (Q∩R) × (Q−R) and determines the preimage. Hence at least 433 distinct Q occur. Some choice of three colours captures at least 44 in X. The complement H=W−X=D∪K has χ=5. Each Q in X is realized as an exact blocked set on H. This domain differs from Z and D.

Restoring any l of the three classes to H raises χ to 5+l. Deleting Q from the restored graph leaves χ=5. Each restored vertex of Q is critical. In particular, in H plus one class every induced subgraph of chromatic number 6 must contain all vertices of that class occurring in the 44 triangles. This holds simultaneously for the same family and all three classes. See TurnWindows, TurnCritical and TurnCores. Finding a single exception would contradict the assumed failure of the split.

## Finite obstruction test

Run python saturation.py 19 --details and python saturation.py 25 --details in this directory with Python 3.10+ and assertions enabled. The graph is represented by clique sums. The program checks the core and the two attachment types. Five copies of the complete four-partite graph with parts of size seven meet a given uncertified core triangle exactly in that triangle. A weak edge receives one such block. Different blocks have no cross edges. In each of the five blocks choose one opposite vertex, assigning five distinct colours across the blocks when the triangle is deleted. Old proper colourings extend by part. On the private family one common extension works simultaneously on all added vertices. This preserves the collapse on D. For the rotated family the five new opposite vertices in its own blocks distinguish each new partition.

For size 25 the graph has 407109 vertices. Its minimum common-neighbour counts for edges and triangles are 14 and 5. Each private rotation has 36 common neighbours. There are simultaneous certificates for all 3116 core triangles, with a score of at least 750 for the tested colouring. The size 19 case has 3044 core triangles and score at least 738. Both graphs have χ=5. Certificates for triangles involving added vertices are not required in this experiment. These examples only exclude an argument based solely on the tested local conditions.

The 19 Lean modules in the parent directory use the E628.Turn namespace and Lean 4.33.1, Type. The manifest checked.json records all 43 theorems. Two strict compilations and two leanchecker replays per module. Each axiom report contains only propext, Classical.choice, Quot.sound.
