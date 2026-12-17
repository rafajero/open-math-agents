# Erdős 628 · P77 · Exact colours, incidence obstructions and triangular faces

Rafael Jerônimo (@rafajero) with Codex, 17 December 2026. Partial research on the (6,3) case of R2.H2. The conjecture and 4.15.3 remain open. This directory supplements P76 (f2ccd6c4d6a4b30e46e6a59e532131e59275d6ac and 7fdd3e5510e49e271765dcf229241f62f66d8f42). Use its dependency order followed by mods. The eight new modules give 30 local theorems in E628.Tight77, checked twice with Lean 4.33.1 and leanchecker. The remaining arguments and finite checks are identified below. For the application fix Window75.fixed throughout, with the original Best, tip, H, base colouring, window, side of size at least 25, subtotal at least 504 and coherent triangle choices. No minimality is moved to a different base.

## Tightness and colours

For a proper witness g after deleting Q, its five-set B is rainbow and uses all labels. On every clique T the image of T minus Q is contained in the image of B minus common(T). Indeed the unique representative of a label of x cannot see x. At equality of sizes both restrictions are injective with equal images (TightImages). For each representative r its colour on the union of the rows outside Q hits each row not supporting r exactly once and the others zero times. The class together with r is stable. The four non-anchor classes partition that union if all rows see the anchor. ExactParts proves these statements and ChainOutside gives a single independent transversal of the exterior rows avoiding the entire core union when the support of r is precisely the core.

If r is mandatory in every exact anchored choice and a tight comparison forces a single possible coordinate x for r, forcePair gives g(r)=g(x) in EVERY admissible colouring by Mixed.repin. Plateau.together then forces a path in each two-colour subgraph for g(r) and a different used colour. In particular for the colour of h the path has to leave any set in which every neighbour of r sees h. This follows by its first step (chainOutside). This argument requires the lock across reanchoring. It does not assert a fixed lock for either interchangeable column separately.

## Five multiple rows · written proof with Lean arithmetic

Use Scene, Ready, J contained in L, integer p≥1 and the original domain U. If M(J)≥5 but Δ(J,p)<5p, P76's supplement forces exactly five multiple rows I, p=3, Δ=14, 6≤n=|J|≤13. To recall the logic, double Hall fails on five rows, all proper subsets pass, hence exactly two common holes. Each residual is a fixed triple and one of the two holes. Compare all-first against all-second, keeping exterior choices fixed. PairBudget.priceIdentity and priceRigid (namespace Tight77) sum the costs of each special column. Equality forces exterior load p−3 and full use wherever available outside I. Every other column has zero loss, load 3 or 4 once p=3, and every directed comparison is tight. Availability of exactly one special column on an exterior row changes one directed difference when we switch. If both are available the two directions differ by one. Thus neither occurs, p=3 and every exterior row is frozen. For any mixed choices, the available sets are unchanged and every row in I still selects one special column, so tightness persists. The lower endpoint uses the written five-cycle proof in P76. All claims about ordinary columns are inside U.

Here is a new proof that n≤11. Let R contain the ordinary fixed columns and X the actual triangle vertices, both as binary incidence matrices. Let i be the indicator of I and append just one special column i to R to form F. Tightness gives

    FFᵀ = XXᵀ + 11ᵀ,      RRᵀ = XXᵀ + 11ᵀ − iiᵀ.

Indeed the four selected columns at each row meet the availability of the other row in 1 plus their triangle overlap. Use the same special choice throughout. This also proves the diagonal and implies that every row relation of X annihilates R and i by taking squared norms, since X has constant row sum three. In particular alternating relations on coordinate rectangles pass to each column.

Let m count ordinary columns and k count those of load four. Let E sum triangle intersections over unordered distinct pairs of rows, D the contribution inside I. Then

    3m+k=4n−5,    2E=10+9n−n²+4k,    D≥15−m.

The second formula counts pairs per column including the special one. The third sums binomial(a,2)≥a−1 over numbers a of core uses. At n=13 the first two allow at most E=1 with m=12, impossible since D≥3. At n=12 they and D≤E force m=11, k=10, E=7.

For an exterior row the sum of its triangle overlaps with the other rows is at most 4·3−11=1. No two core triples can share two ordinary columns. Otherwise at most four of the seven exterior rows meet either shared column. Each of the remaining at least three must meet both triples, hence contain both distinct remaining columns. They then pairwise overlap in the triangle coordinates, contradicting the exterior bound.

Let a be the number of core uses of the unique column of load three. The other ten columns give D≥5−a. A load-four column with j core uses co-occurs with ordinary columns 12−j times. There are ten possible other columns. The column of load three has just 9−a such incidences, hence is missing from at least 1+a of the ten lists. Across the load-four columns the repetitions beyond the first occurrence therefore total at least

    120−(15−a)−100+(1+a)=6+2a.

These repetitions are at most twice the sum over unordered column pairs of binomial(co-occurrence,2). By double counting this counts pairs of rows with two ordinary columns in common. Core pairs contribute zero by the preceding paragraph. For pairs involving an exterior row the ordinary intersection is 1 or 2, so the latter sum is E−D. This gives 6+2a≤2(E−D)≤4+2a, impossible. The arithmetic implication is formalized in orderBound. The incidence reductions are written proofs.

## Reproducible controls and scope

Run python3 stress.py. For the six-row example, each ordinary column (0,1,2,3,4) forces respectively a unique coordinate (4,2,1,3,0) and the two special alternatives both force 5 when selected. Top 60 minus need 46 gives 14. All 32 systems pass. Realize the listed coordinates by the edges of the six triangles. Join each column exactly to the union of its supporting rows and h to all coordinates. Add the base triangle h,b,u, with b seeing coordinate 6. The base colouring uses the three strips plus one label for columns. The other outside label may be unused. Each of the eleven choices has a proper rainbow witness. The program checks recovery, every subset price and all 83 triangles. The two Mixed.possible orientations have no endpoint contacts by Mixed.endAt, since neither b nor u sees a column. The mixed-pair tests are vacuous in this graph. Stability, traceOK and the required hits are checked directly.

This 17-vertex graph has rank FOUR, not eight. Recolouring a selected ordinary representative to the anchor label alone already destroys the universal palette. The alternative blocks are not asserted to be the entire exact list. Each rotated face has at most three common neighbours. In a full realization even with new vertices, the ordinary columns 0,1,2,4 each co-occur with every other column, so they have no neighbours in U by independence. Each is mandatory where used and its matched coordinate is unique. For each such use, the Kempe path for its label and h must visit a new vertex outside the coordinates, U and h,b,u. Indeed the coordinates, b and u all see h. The first vertex of that path after the column sees it and misses h. The witnesses need not be distinct.

Enumeration commands for the reduced necessary conditions

    python3 seeds.py >seeds
    g++ -O3 -std=c++17 grow.cpp -o grow
    ./grow <seeds 2>growlog
    python3 verify_profiles.py
    python3 crosscheck.py

Core rows are generated by adding triples up to identical-column symmetry, canonicalizing over permutations of the current rows. The three coordinate partitions on five rows are unordered. Keep the Gram matches with disjoint exact covers. In each extension use four old or fresh ordinary columns up to permutation of identical supports, and one old or fresh vertex in each of three strips. Exterior rows may be ordered by the packed intersection vector on I, with ties unrestricted. An exterior row must contain a vertex outside the union of I by outerCover. The sum of coordinate loads of each row plus n equals its F load sum, at most 17 on I and 16 otherwise. Each new row adds at least three to the total squared coordinate loads. For a candidate final t the total equals 25+9m+7k−t² and is maximized at the smallest possible m, at least max(current m,t−1). Fresh columns require three remaining rows, and all restricted covers remain necessary on earlier rows. Three bits per row suffice for the packed intersection sums. This enumerates projections, not all graphs.

Of 271637 terminal records, 34199 remain after identifying equal labelled column and coordinate support multisets (strip assignments forgotten). Of these, 10682 admit simultaneous disjoint covers per row. Counts by order 6 through 11 are 7, 6, 238, 3149, 5896 and 1386. These are NOT isomorphism counts. An independent coordinate-colouring check of the same terminal records agrees exactly. Further quotienting the surviving supports at orders six and seven by row permutations preserving I gives four and six types respectively, in crosscheck.json. This second check does not independently certify the generator or prove graph realizability.

## Faces · conditional gain

For any other triangle T, its five representatives must hit C=W minus Q and its common neighbours A. Otherwise they cannot mix Q and A by stability and cannot all lie in Q by size. If all lie in A, recovery forces Q=T. Apply this to a triangle consisting of a tip x and the edge provided by P76 edgeInside. This gives a triangle inside C seen by x (CoreHit), so at most two labels are available at x. Thus a partition reaching three faces reaches one entire column z with the same inserted colour i at all three tips (ThreeFaces).

Consider only partitions of C obtained from deletions of swapped faces. All five colours occur on C by coreRank, and a common partition permits alignment by a single permutation. In a full column the i-class is stable and anticomplete to Q. If it fails to dominate C, choose a vertex outside it with no neighbour in it. Recolour the vertex to i. It misses at least one tip x by the definition of C. The old completion at x still works since the remaining leaves avoided i. The partition changes because i was used. This is ExtraPart.secondRestriction.

Consequently if C has no independent dominating set anticomplete to Q then there must be at least ceil(3|A|/2) partitions, hence at least eight for five extensions. It suffices even to rule out such colour classes in full columns. To see the count, for each z take a full-column count a and the number b of face incidences in partitions reaching at most two faces. Then 3a+b≥3. If a=1 the new restriction gives b≥1. Therefore 2a+b≥3, and each partition pays at most two in this weighted count (LeafCount). In general if d columns have just one full restriction and no partial incidence, 2 times the partition count is at least 3|A|−d. Each such column requires an independent dominating class as above and all the Kempe connectivity constraints of P76. With precisely five partitions all five columns require it. Distinct columns need not give distinct dominating sets.

This gives a new necessary condition, not an upper bound on partitions. No independent deficit is proved in the same window. For cost pr the adjacent difference is still 2p|U|−8|J|−r, so choose max(1,floor((8|J|+r)/(2|U|))) for nonempty U. The P75 capacity thresholds are unchanged. In particular, with five extensions per row the fourth capacity remains 4N, one above 4N−1 with no credit. The 504 bound stays on the original base. Next test whether the dominating classes can coexist with simultaneous face restrictions and forced external paths.
