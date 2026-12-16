# Erdős 628 · P67 · Ambient lists and exact capacities

Rafael Jerônimo (@rafajero) with Codex, 16 December 2026. Partial results for the (6,3) branch. The universal shortfall, R2.H2 and the conjecture remain open in this work. Sources include [R2 by @aptimass](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos628.erdos_628.R2.lean), [R3 by @yuka30240](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos628.erdos_628.R3.lean), [@rautej1's colouring interface](https://github.com/lefttosolve2/open-math-agents/pull/255536), our [separate reduction](https://github.com/lefttosolve2/open-math-agents/pull/299239) and [P66](https://github.com/rafajero/open-math-agents/tree/e63fac4baf5b1ab06b5dc6c88f28d8af8fb6ef11/research/erdos628/P66).

## 1. Global and chromatic tests

Let W be the ambient vertex set, Γ its common-neighbour operation and T a triangle. A global candidate is a stable five-set B inside Γ(T) with Γ(B)=T. For every triangle R require |B−Γ(R)|≥|R−T|. This includes every face produced by a change of base. The comparison set of P65 need not meet all test triangles at the same point.

Require also χ(Γ(A)−T)+|A|≤5 for every subset A of B. This implies the distance test for every clique R, by taking A=B∩Γ(R) and observing that R−T is a clique inside Γ(A)−T. All genuine transversals pass these tests.

An exact list additionally tests a finite labelling of W−T. Each vertex must be assigned a nonneighbour in B, with b assigned to b for b in B, and adjacent vertices assigned distinct labels. This is equivalent to a proper five-colouring with B rainbow. At χ(W)=8 and ω(W)≤4 the list is nonempty exactly when χ(W−T)≤5, even when one specified member of Γ(T) must be used. The converse uses Cross.allLabels and replacement of one representative by another of the same colour. The equivalence does not require a critical graph, minimality or a hypothetical counterexample.

## 2. Exact capacity, with the quantifiers separated

Take a family L of triangles and a vertex h common to their neighbourhoods. Put U equal to the union of Γ(T)−h. For each triple A in U let c(A) count triangles in L with at least one exact list member containing D=A∪{h}. The witness colourings live on all of W−T. Given a simultaneous system on W we can realize the entire support of a fixed D, by replacing the choices on those triangles only. Different D may require different maximizing systems.

Under the (6,3) counterexample assumptions, whenever m=c(A)≥2 the supported triangles have a common edge K. The slot bounds of P66 hold with m itself, including 2m+24≤|W|, strengthened to 2m+26≤|W| when |Γ(K)|=14. The proof preserves the separate constraints on Γ(K)∩Γ(D), Γ(K) outside D∪Γ(D), and the mixed boundary.

Each selected five-set pinned at h contributes four triples. Consequently, if all pinned lists on L survive then the sum of c(A) is at least 4|L|. When |L|≥22 a total at most 87 already implies a failed deletion colouring at some T in L. GlobalResult.alternative proves that the disjunction of an empty exact list and this shortfall is equivalent to finding T in L with χ(W−T)≥6. The individual capacity upper bounds still need a structural argument to force a shortfall.

## 3. Precisely which counts can interact

For each ordered pair i≠j and the corresponding P63 overlap Z, charge only triangles disjoint from Z with Γ(T) contained in Z and a nonempty exact list. Adapting Trio.distinctAt and Trio.scoreBound gives 504≤subtotal≤score under the same floor hypothesis as Turn.raised. These are incidences across twenty ordered domains. They do not have to be 504 distinct triangles.

For the base edge K, common neighbour u and proper five-colouring f of W−K−u, Z is u together with the other three colour classes. For a P65 side using a set S of three colours, a representative shared with a charged triangle must have colour outside S∪{i,j} and cannot be u. The complementary pair therefore gives disjoint common neighbourhoods. A mixed pair leaves just one possible colour and a pair inside S leaves two. GlobalResult.simultaneousBounds combines the lower bounds 504 and 88 with this disjointness for the same base and colouring. It does not subtract counts on different domains. No hypothesis is inherited by an induced subgraph without proof.

## 4. Reproduction

The eleven Global modules in the parent directory contain 49 new theorems. Lean 4.33.1, warnings as errors, two builds, leanchecker on both, #print axioms throughout. Only propext, Classical.choice and Quot.sound occur. The name and source inventory is in checked.json.

Run python3 run.py with cadical on PATH. The bundled Python code generates results.json, capacities.json and witnesses.json. It checks witnesses directly. These finite tests are outside Lean and use no assertion that a tested graph is a counterexample.

* In the marked examples of P66 (orders 101, 165, 229, 741) enumerate all triangles and five-sets. A comparison is skipped only when its intersection with the available neighbourhood is already below or at the allowed size. Test the costs on a representative of the surviving orbit and verify the rotations. The 741-vertex example has 17,088 triangles, of which 16,020 have fewer than five neighbours in common. Of 443,576 initial entries, 348,880 recover T and 345,676 pass distances. The cost test removes none of these. All 44 previously chosen sets survive in their lists. The graph already admits a split.
* For a separate 13-vertex test, join a triangle to an independent five-set, and join three of those five vertices to a disjoint five-cycle. The five-set passes every triangle comparison, but the three anchors leave a five-cycle of cost 3+3. This checks strictness of the two local tests without claiming ambient rank eight.
* The 199-vertex graph is the second Mycielski iterate of the join of an edge with the Mycielski graph of a 23-cycle. By the usual Mycielski theorem χ=8 and ω=4. The 22 test triangles use the edge and distinct cycle clones. Their common anchor is the inner apex. Of 330 pinned choices per triangle, 250 recover the triangle, 242 pass all 3,696 triangle comparisons and the price test, and each of the 242 has an explicit proper witness. A rotation of the cycle transports the witnesses to the other tips. In the pool of 95 vertices, the 138,415 triples have capacities zero, one, two with counts 135,567, 2,176, 672. Their sum is 3,520. This tests the anchored family in isolation. In particular the proposed base triangle {45,46,96} has only two common neighbours, so the five-colouring of its complement required by P63 is impossible. This example does not refute the requested general implication.
