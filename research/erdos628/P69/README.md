# Erdős 628 · P69 · Equality and two-colour paths

Rafael Jerônimo (@rafajero) with Codex, 16 December 2026. [P68](https://github.com/rafajero/open-math-agents/tree/53f9d89901ea961a1865d32a978211123ae6b86f/research/erdos628/P68) supplies the domains. These are partial results on (6,3) in [R2 by @aptimass](https://github.com/lefttosolve2/open-math-agents/pull/159874). The universal deficit, R2.H2 and the conjecture remain open here. Lean source in ../TightPalette.lean, namespace E628.Plateau, finite ambient type in Type.

## 1. Capacities and equality

Use the P68 scene, the initial edge hb with common neighbour u and the fixed side L of triangles with anchor h. Write P=Γ(Q), D=W−Q. A pin at Q is a five-set B in P containing h and realizing all five colours in some proper five-colouring of D. The colouring may depend on Q and B. For each Q, take the union of all triples in B−h over its pins. Count once per (Q,triple), even if many colourings give it. Let T count the resulting incidences, Rb and Ru restrict to triples without mixed contacts on each respective base, and I require both restrictions.

For every supported triple the contacts can occur on at most one edge, so T+I=Rb+Ru. Suppose all Q have a pin. Let N=|L| and M count the Q admitting at least two distinct pins. One pin contributes at least 4,3,3,2. Two distinct four-sets share at most one triple. Thus

    T ≥ 4N+3M,   Rb,Ru ≥ 3N+2M,   I ≥ 2N+M.

The first equality at 4N means uniqueness at every Q. Equality at 3N additionally requires exactly three silent triples per Q on that edge. Equality at 2N is equivalent to equality at 3N on both edges. In particular, with N≥22, equality at 88, 66 or 44 requires N=22. These statements concern actual capacities. A geometric ceiling can have slack.

## 2. Universal colour condition

Suppose χ(W)=8, ω(W)≤4. For Q a triangle, Cross.allLabels makes every proper colouring of D with at most five labels see exactly five on P. For a pin B, uniqueness is equivalent to the following condition for every such colouring. B is rainbow and every vertex of P outside B has the colour of h. Indeed one can choose h and representatives of the four other colours. An additional vertex of another colour can replace its representative. Conversely an alternative pin would repeat h's colour in its witnessing colouring.

Swapping one bicolour component shows that every pair in a unique pin is connected in its two colours. Each extra common neighbour must be connected to h using its colour and any other available colour. This also holds for a mixed contact satellite z forced to match h by Mixed.lockAt. A failed connection can require a second pin. It need not erase the list.

## 3. A directed refinement and an edge that can be avoided

For each x in D−P assign any missed vertex a(x) in Q, independently. Give vertices in P arbitrary names. Fix two colours r,s in a proper five-colouring g of D. Allow steps along an edge from r to s, and from s to r only when the two names agree. There is a directed walk from P of colour r to P of colour s for every assignment. The proof of this step only uses χ(W)=8, |Q|=3 and the colouring hypotheses.

Indeed, if R is the set reachable from the starting vertices and misses the targets, the r vertices in R together with the s vertices outside R are independent. Give them one new colour. All remaining vertices of these two colours lie outside P and can take the colours of their missed vertices, using distinct colours on Q. A conflict would be an allowed backward step out of R. Retain the other three colour classes with disjoint labels. This uses at most seven colours. The Lean proof uses a closed set R and subadditivity.

For b and u adjacent and both adjacent to h, outside Q and P, we can choose a(b)≠a(u). Otherwise they see the same two members of Q, giving a five-clique with h. With r=g(b), s=g(u), this suppresses u→b. If a common neighbour of Q of colour r sees u, u is already reachable from a source without using bu. Thus the forward step b→u is unnecessary too. Under uniqueness, the endpoints are the actual representatives of these two colours in B. If those representatives are disconnected after dropping bu, the pin cannot be unique.

A second test uses the conflict edges in D−P whose endpoints have equal names. For every vertex cover C of these edges, χ(P∪C)≥5 since the rest fits on Q. As P is independent, χ(C)≥4. In every admissible g all ten unordered colour pairs occur on conflict edges for every fixed assignment. Otherwise the other three classes give a forbidden cover. This counts necessary edges and does not give an upper bound on their number.

## 4. Adjusted criterion

If at least m different Q require a second pin, any of the three geometric ceilings of P68 at most 87+3m, 65+2m, 43+m respectively implies χ(W−Q)≥6 for some Q in L. For instance m=1 gives 90,67,44. In a nonsplit scene the lower bounds and the original filtered subtotal ≥504 hold simultaneously under Floor on hb. The two sums count different objects. There is no transfer of Floor to hu or of criticality to an induced subgraph. A uniform upper bound or a forced empty list is still missing.

## Reproducible checks outside Lean

Run python3 test69.py PATH_TO_P68 and python3 paths69.py PATH_TO_P68 with the P68 certificates in the indicated directory. Run python3 rank8.py independently. The private reproduction archive includes these inputs. The public P68 scripts regenerate them with CaDiCaL. The first two tests examine specified witness colourings, without asserting an exhaustive search over colourings.

* Eight old models, 95 witness colourings on L, 1,900 ordered tests. For the chosen names each failed directed test yields a checked proper colouring on W using at most seven colours. Ordinary connections survive in 92 of these ordered tests. The models have χ=4.
* To the 2,719-vertex graph add a fresh path of length three for each of the ten pairs of the five common neighbours of each of the 22 selected triangles. No new triangles occur. All 728 recorded colourings extend. The 440 ordered connections in the 22 chosen colourings survive even without bu. For each Q we can name the internal vertices of every new path differently. None of the 440 directed connections survives this test. We verified the resulting colourings. The 3,159-vertex graph still has χ=4.
* Actual rank eight. Join K₂ to F=M³(Cₙ) for n=23,45,89. Here M is Mycielski's construction. F is triangle-free, vertex-critical and 6-chromatic. For clarity, M adds independent shadows seeing the old neighbours of their originals, and an apex seeing all shadows. Colour shadows as originals and give the apex a new colour for the upper bound. In a colouring using only the old number of colours, replace each original of the apex colour by its shadow's colour. Those originals form an independent set. This eliminates that colour from the original graph, a contradiction. Triangle-freeness is preserved. For vertex criticality, deleting an original allows use of an old deletion colouring with all shadows in a new colour and the apex in an old one. Deleting a shadow allows lifting the deletion colouring for its original, with that original and the apex receiving the extra colour. Deleting the apex permits the full old colouring lifted to shadows. The base odd cycle is vertex-critical. The script verifies these deletion colourings individually.
* In the join, χ=8, ω=4, and deletion of any vertex lowers χ. Choose h as the last apex. There are at least n last shadows of degree five adjacent to h, obtained by shadowing each cycle vertex three times. Each with the two hubs gives a Q with exactly five common neighbours including h. Its complement is F minus that shadow, of rank five. Every five-colouring gives the unique pin because a missing colour would extend to the shadow. Any 22 give total 88. These triangles share the hub edge. The join has a complete join decomposition, cannot supply a disjoint base triangle, and has a (6,3) split. Indeed one hub with any edge xy of F leaves the other hub joined to F−{x,y}, of rank at least five before the join. A four-colouring of F−{x,y} would force common neighbours of that edge by the clique palette lemma, impossible in a triangle-free graph.

The next question is whether the P63 disjoint base and the simultaneous deletion constraints force one of the conflict covers into three colours or force more independent failures of uniqueness than the geometric ceilings allow.

Prior work checked includes the P46 Kempe switch, P60 palette, P64 ordinary two-colour paths, P67 exact lists and P68 contacts in this repository, the Mathlib SimpleGraph colouring and paths files, [the problem and forum](https://www.erdosproblems.com/forum/thread/628), and related [double-critical graph literature](https://jad-issa.com/documents/double-critical-2020.pdf). No priority claim.
