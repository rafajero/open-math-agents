# Erdős 628 · P71 · Integer dispersion and forced alternatives

Rafael Jerônimo (@rafajero) with Codex, 16 December 2026. Partial results on the (6,3) case of [R2 by @aptimass](https://github.com/lefttosolve2/open-math-agents/pull/159874). See [P70](https://github.com/rafajero/open-math-agents/tree/86cd42c50b3920d360c5d1931eb712b67f848172/research/erdos628/P70). The universal shortage, R2.H2 and the conjecture remain open here.

## 1. Fixed systems

Work with a finite simple graph on W and the P68 scene. The same proper five-colouring off H={h,b,u} and three fixed labels determine a side L of triangles Q seen by h. A pin at Q is a five-set in Γ(Q) containing h, rainbow in some proper five-colouring of W−Q. The main application has χ(W)=8, ω(W)≤4. Results about dispersion only need the individual distance tests and cardinalities specified below.

Assume the anchored lists are nonempty. Choose a primary pin F(Q) for each Q once and for all. For each row admitting an alternative, choose a second pin distinct from F(Q). Otherwise repeat F(Q). Freeze both systems before taking any subfamily. The second system is used to count alternatives. The primary choices are never changed during comparisons. Let M(J) count the rows in J with alternatives.

Take any J⊆L with t rows. Remove a common core D and denote the residual primary sets by A(Q). Each has size n=5−card(D). For the application D={h} this is four. Take U of size u containing all A(Q). For the multiplicity bound D must also be common to the second system and U must contain its residual sets. The allCores theorem separates these hypotheses. In particular one may use a larger core without conditioning unrelated rows.

Write R for the sum over ordered Q,T in J of card(T−Q), so the diagonal contributes zero. P67 and DR11 give

    card(T−Q) ≤ card(A(Q)−Γ(T)) ≤ card(A(Q)−A(T)).
    4R ≤ u t².

For every integer p put l=nt, Z=(t−2p−1)l+p(p+1)u and Δ=Z−R. When u>0 the minimum of Z is attained at floor(l/u), or at its maximum with 1 if p must be positive. There can be ties. We prove Δ≥0 and the stronger result

    M(J) ≤ Δ                      for every integer p ≥ 1.

This also holds with M replaced by the total number of points added to the primary choices by the second fixed system.

## 2. Proof and rigidity

For a point x in U write a for its number of primary occurrences, and g for its number of occurrences in a row envelope containing each A(T) and contained in Γ(T). Double-counting gives the sum of card(A(Q) minus the envelope at T) as Σ a(t−g). This is at least R. The difference from Z is the sum of nonnegative quantities

    loss(a,g) = (a−p)(a−p−1) + a(g−a).

With envelope A, Δ equals the sum of integer penalties plus the sum of directed distance excesses. Equality requires all directed distances to be exact and every load to be p or p+1, and conversely. Every off-range load costs at least two units. With envelope Γ, each column with g>a costs at least p, since loss(a,g)≥p+(a−p)² in this case.

For the pair of systems, take the envelope to be the union in each row and write b for the second load. Then a,b≤g≤a+b. For p≥1,

    loss(a,g)+loss(b,g) ≥ (g−a)+(g−b).

For g≤2p the difference is bounded below by twice the integer penalty at g. For g≥2p the lower bound is (g−p−1)²+(p+1)(p−1). Summing and dividing by two proves the stated strengthening. See bid, account, paired and fullBound.

## 3. What the geometry can decide

In a row Q, retain a four-set in Γ(Q)−h only when all four of its triples pass the P70 filters in both orientations and the entire anchored five-set passes the P67 distance inequalities against every triangle. These blocks are computed without solving the exact list for the row. Their union over J is a valid U, contained in the original region for J. Every pin survives.

There is a limit to pure dispersion. The theorem independent proves that if every row has any surviving block, an arbitrary simultaneous choice already satisfies the integer dispersion bounds over all subfamilies. Even the bound on the combined mass with a second choice holds for any other such selection. Thus these inequalities alone do not resolve compatibility after the full local distance checks. An upper bound on U needs justification for the actual choices.

If Δ<p for p≥1 in the block union, every residual pin equals U∩Γ(Q). There is a unique pin per row. The P69 palette is frozen in every admissible colouring. Every common neighbour outside U except h is linked to h by the Kempe chain for each of the four other colours. This conclusion uses the threshold p even for positive slack strictly below p.

## 4. A test without colourings

For a possible h-colour fibre E in Γ(Q) put X equal to all vertices outside Q and Γ(Q) with no neighbour in E. This may be much larger than the exterior part of an actual colour class. Name every exterior vertex by a non-neighbour in Q. Among exterior vertices y adjacent to E, count those for which every possible name in Q is already used by a neighbour in X.

If a naming makes this count less than four, E is impossible. Indeed the count is monotone in X and the actual colour class must force four different colours by P70. The superset itself need not be stable. One naming per E suffices. This test does not assume criticality of a subgraph.

* With Γ(Q) of size five, use E={h}. More generally test every E containing h with card(E)+4≤card(Γ(Q)). If all fail then the row has an empty exact list in the rank-eight setting.
* To force a second pin it suffices to refute E=Γ(Q)−A for every surviving four-set A. For any particular known pin it suffices to refute its own complementary fibre. The P69 gaps on either pivot and P70 positive excess also certify alternatives.
* If k distinct rows of J have such triggers, k>Δ or k>0 and Δ<p suffices to force an empty list somewhere in L. The previous capacity thresholds 87+3k, 65+2k, 43+k still suffice when card(L)≥22. The stronger P70 credits remain available separately.

With no (6,3) split and Floor on hb the filtered subtotal is at least 504 on that edge simultaneously with these row and dispersion inequalities. There is no addition of the subtotal to the incidence sums and no transfer of minimality to hu. We have not proved an unavoidable shortage for arbitrary W.

## 5. Validation and sources

The new file ../GlobalSpread.lean has 55 locally checked auxiliary theorems in E628.Spread. The formal graph layer uses finite ambient types in Type. The sources used include S28 from [the Sumner proof](https://github.com/rafajero/open-math-agents/blob/307672645cd65c45d380074ec5e85167f630b77a/proofs/wp-sumner-s-conjecture.lean#L4464), the integer dispersion refinement DR02 and the VH01 transfer DR11. The earlier proof credits @neeldhara and @Stefano299, as detailed in Full28. The two supporting files Dispersion.lean and ErdosDisp.lean are the original versions from VH01. Use the Sumner source as Full28.lean (SHA-256 d29827ebfdaa9d173baec4ddccb6cd9c102de0bd7697085ac5136a227fdec91a) and the matching OMA statements, then build those two files with GlobalLabel available and the new file with CommonCovers available. Checked prior research notes, Mathlib finite sets, graph colouring and paths, the [problem](https://www.erdosproblems.com/628) and its [forum](https://www.erdosproblems.com/forum/thread/628). No priority claim.

Reproduction outside Lean uses Python 3 and a C++17 compiler supporting unsigned 128-bit integers. Run python3 outside71.py PATH_TO_P68 and python3 scan71.py PATH_TO_P68 with the P68 inputs alongside their Python files. The latter uses the P70 rank-eight control generator rank70.py.

* The 8 P68 models and the 3,159-vertex extension have 115 selected rows and 120 possible fibres by size. The exterior superset test gives at most one unavoidable endpoint in each case. For the 2,719-vertex control, the older counts include 504 on both bases and 88, 66, 66, 44 incidences. This test excludes its local data from a tight rank-eight configuration with the recorded neighbourhoods. All nine graphs themselves have rank four.
* The subfamily scan checks 37,756,919 nonempty subfamilies in 9 configurations, covering 51,414,884 pairs of subfamily and core by grouping cores of equal size. Among subfamilies of size at least two, 13,655,643 pairs have a larger core than {h}. The controls consist of four earlier multi-row systems, three P70 rank-eight examples lacking a tight disjoint base, and two abstract set systems. The lines of the order-three projective plane attain equality with thirteen rows at separation three. The seven-point example uses separation one. These set systems are only incidence tests. The scans do not enumerate general rank-eight graphs.
