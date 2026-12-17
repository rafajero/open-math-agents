# Erdős 628 · P70 · Simultaneous covers and a local deficit test

Rafael Jerônimo (@rafajero) with Codex, 16 December 2026. Partial results on (6,3) for [R2 by @aptimass](https://github.com/lefttosolve2/open-math-agents/pull/159874). See [P69](https://github.com/rafajero/open-math-agents/tree/a6a65da8538d1b40c323bc1e1f8de88fd0432293/research/erdos628/P69) for the starting point. The Lean file ../CommonCovers.lean uses namespace E628.Coherent and finite ambient types in Type. The universal deficit, R2.H2 and the conjecture remain open here.

## 1. Simultaneous choices

Work inside W with χ(W)=8 and ω(W)≤4. In the P68 scene, H={h,b,u} is the base triangle and f is one proper five-colouring off H. Fix three labels S. Each Q in L is a triangle in those classes with common neighbour h. Put P=Γ(Q), D=W−Q, R=D−P. The set P is stable. Name each vertex of R by a non-neighbour in Q. Conflicts are edges in R between equally named vertices. A cover is a vertex cover of those conflicts inside R. We take its chromatic number in the whole induced graph.

On the three classes use the vertex of Q with the same f-label. On b and u use distinct missed vertices, possible by P69. The functions can depend on Q. Their rule on the three classes and f itself are simultaneous. Let Y comprise the remaining two classes minus P. For t=b,u let A(t) be its conflict neighbours in the three classes. This is stable. Each of the four unions of Y, a choice of {b} or A(b), and a choice of {u} or A(u) covers every conflict.

All four covers have chromatic number at most four. P69 gives the matching lower bound for every naming, since a three-colour cover plus P and the three classes named by Q would give seven colours. Thus each is optimal, Y has rank two, and there must be an edge between the two chosen end sets. In particular the two arms are nonempty and have an edge between them. That edge need not be a conflict. Both pivots use the original f. A derivation of three colours would have to refute the scene.

The no-join assumption alone gives no additional restriction once both disjoint triangles have five-colourable complements. Indeed across a complete cut P lies on one side by stability. Every vertex of D has a same-colour representative in P by the palette lemma, hence lies on that side. Apply this to H as well. The complements overlap since D needs five colours and H has only three vertices. They cover W.

## 2. Forced endpoints

For any proper colouring g of D with at most five colours, let E be the fibre of g(h) on P and X its fibre on R. Fix the naming on X. A vertex y in R adjacent to E is forced if every name it may take is already used by a neighbour in X. These are exactly the minimum possible opposite endpoints in R adjacent to E of conflicts with X, ordered by inclusion. Each unforced y can avoid all such conflicts independently and X is stable.

The forced vertices realize exactly the four other colours. For each other colour s, start at E and follow the P69 directed rule from g(h) to s. If no first return to g(h) outside P is possible, E together with its s-neighbours is closed and misses the s-fibre of P, contradicting the directed cut lemma. Minimize endpoints while fixing the naming on X and apply this argument for each s. This strengthens the unordered pair condition. See firstEdge, minimize, testHard and spectrum.

Define room(Q) as the largest size of a subset E of P containing h admitting X⊆R with E∪X stable such that every naming on X forces at least four endpoints adjacent to E. The empty maximum is zero. No colouring of D occurs in this test. If g exists then room(Q) bounds its h-fibre on P. Thus d(Q)=max(0,card(P)−room(Q)−4) is a lower bound on the number of extra representatives of other colours. If room(Q)=0 then no g exists.

## 3. Counting extra choices

A pin is a rainbow five-set B in P containing h for some admissible g. For a fixed g write e(g)=card(P)−4−card(E). Each of the e(g) vertices outside B with colour different from g(h) can replace its unique same-colour representative in B. Every replacement produces a new pin. In a union of closed components of colours g(h),s avoiding h, exchanging the colours raises e by the number of g(h) points of P in the union less the number of s points there. The resulting colouring admits a fresh choice of B. See swing.

Use a nonnegative integer a(Q) certified by any one of the following.

* a(Q)≤d(Q).
* a(Q)≤e(g) for a witnessing colouring, including after a switch.
* a(Q)≤1 with a P69 Gap on either pivot or with two known pins.

Use the maximum of separate certificates for a triangle. There is no addition across unrelated colourings. If all lists are nonempty, M, the number of triangles with multiple pins, is at least the number of positive a(Q). Write K for the sum of the a(Q). One can include the indicator of multiplicity in the maximum, so K can be chosen ≥M. K counts credits and can exceed the number of triangles.

## 4. Adjusted ceilings

Count triples outside h supported by pins, once per (Q,triple). In a domain charging at least n triples per pin, a single row costs at least n+(n−1)a(Q). Indeed, when adding a new replacement x, all its triples avoiding x already lie in B−h. At most one such triple exists. Triples containing x are fresh since x has not occurred before. A second pin of unspecified form uses the P69 intersection bound. This proves the row bound and hence the following necessary lower bounds for N=card(L).

    Total ≥ 4N+3K
    Each one-base reserve ≥ 3N+2K
    Two-base intersection ≥ 2N+K

The reserves keep triples with no mixed contact on the indicated bases. If N≥22, a respective P68 geometric ceiling ≤87+3K, ≤65+2K or ≤43+K implies a triangle Q with χ(W−Q)≥6. The localDeficit theorem is more targeted. Filter the chosen domain for a single Q by P68 possible. Fewer than n+(n−1)a(Q) survivors imply an empty exact list at Q, regardless of slack elsewhere. For a(Q)=1 the three required row sizes are 7,5,3. For a(Q)=3 they are 13,9,5.

When (6,3) fails and the original edge satisfies Floor, the filtered subtotal ≥504 on hb holds simultaneously with all four bounds. Neither minimality of hu nor inherited criticality of induced subgraphs is assumed. The subtotal counts different objects. We have no proof that a row is deficient or that K must exceed the available slack.

## Reproduction and controls outside Lean

Run python3 test70.py PATH_TO_P68 with the P68 inputs, and python3 rank70.py. The low-rank checks use recorded colourings. No exhaustiveness over colourings is claimed. The 8 models of rank four yield 93 selected triangles across the models, 95 witness records and 380 covers. In 153 covers, merging the two end sets works immediately, on 49 distinct selected triangles. All 95 colourings fail even the cardinality test for the chosen names on X. They do not meet the rank-eight assumptions.

The P69 example with a complete join rules out relying on vertex criticality and rank eight alone to force M positive. To test the larger credit, let F be the twice iterated Mycielskian of an odd cycle of order at least 23, let J be the complete join of F and two adjacent hubs, and take W to be the Mycielskian of J. In each Mycielskian, independent shadows see their original's old neighbours and the new apex sees the shadows. The construction raises χ by one and preserves vertex criticality as proved in the P69 note. The clique number remains four at the final step since a clique using a shadow and no apex can replace the shadow by the original. The complement is connected via the apex, old vertices and their own shadows. So W is vertex-critical of rank eight without a complete join.

Choose h as the apex of F. Choose 22 degree-four neighbours v of h in F, available by shadowing the cycle vertices twice. For each v take Q to be v and the two old hubs. Then P consists of the four old neighbours of v in F and their four final shadows. Colour F−v with four colours, the final shadows with a fifth and the final apex with an old colour. The four old neighbours see all four colours, since otherwise v could be restored. This certifies a(Q)=3 and four explicit pins. They witness 13 triples per row and 286 incidences overall, versus the binary lower bound 154. There may be other colourings. The script checks the witnesses and every vertex deletion at orders 195,371,723.

This last family lacks the required tight disjoint base. A disjoint triangle must consist of a hub shadow and an old edge xy of F, since F is triangle-free. The remaining originals include both hubs joined to F−{x,y}, of rank at least four before joining. Indeed three colours there would force a common neighbour of xy by the palette lemma for χ(F)=5. Thus deleting the disjoint triangle leaves rank at least six. The examples already have a (6,3) split.

Sources checked include this repository's P65–P69 work, the Mathlib simple graph colouring and paths material, the [problem](https://www.erdosproblems.com/628) and [forum](https://www.erdosproblems.com/forum/thread/628). No claim of priority. The next test is to combine forced endpoint spectra on both pivots with the P68 possible triples in the same row.

## P70 addendum · Distance with the anchor retained

The VH01 / DR11 transfer of the Sumner dispersion argument (Rafael Jerônimo with Codex) suggested keeping h when projecting the P67 distance bound. For every triangle T, a supported triple A at Q necessarily satisfies

    card(({h} ∪ A) ∩ Γ(T)) ≤ 2 + card(T ∩ Q).

Indeed a witnessing pin B contains {h} ∪ A and has at least card(T−Q) vertices outside Γ(T). When T sees h and A excludes h, at most 1 + card(T ∩ Q) members of A see all of T. In particular two points shared with a disjoint triangle seeing h are already forbidden. This test uses the distance result at a single pin and needs no simultaneous selection from different rows.

Use this condition to filter the P68 possible rows before summation. Theorems prunedDeficit and cutRow retain the local and summed criteria above. Six further results bring this file to 42 verified Lean statements. In the low-rank test prune70.py, take 11 independent pairs of disjoint triangles seeing h. The triangles of each pair share two exterior common neighbours and each has two private ones. Complete H through h using b,u with no further edges. All 88 candidate incidences pass P68 possible. The strengthened test retains 44. This shows strictness of the filter only. The graph has 135 vertices and χ=4, so these numbers give no upper bound for the rank-eight branch.
