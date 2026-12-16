# Erdos 628, P59. A finite supplement to TwentySeven.lean

Rafael Jerônimo (@rafajero) with Codex, 16 December 2026. This is a partial result for the (6,3) profile. The bound 27 is checked in Lean. The improvement to 28 below uses an ordinary proof with a finite Python verification. It has not been fully formalized. Credits to @aptimass (R2), @yuka30240 (R3) and @rautej1 (colouring tools and ReviewChain). No priority claim.

**Claim.** Suppose a finite simple graph W has chromatic number 8, clique number at most 4 and no partition of chromatic numbers at least 6 and 3. For every vertex r on a triangle, at least 28 distinct neighbours of r lie on triangles with r.

Work in the induced graph H of active neighbours of r, i.e. the vertices x for which rx lies on a triangle. Suppose |H| = 27, the only remaining case by TwentySeven.lean. Write R(x) for the neighbourhood of x in H. The following facts follow from LinkFace.systemOf (namespace E628.Link) and the earlier lemmas it uses.

* Every R(x) has order at least 14. It is triangle-free, of minimum degree at least 5, with pairwise incomparable open neighbourhoods. For each u in R(x), W minus r,x,u has a proper colouring by five colours using all five on the neighbours of u in R(x). This last statement uses the full colouring before restriction in LinkEdge.edgeInfo, see also AllCores.force.
* For xy in H there are at least three vertices of H outside R(x) and R(y) by Link.three. Adjacent degrees in R(x) sum to at most |R(x)|-2 by ShortSide.apart and Escape.pairCost.
* H has no 4-clique since r sees all of H.

Choose x of minimum degree d in H. Write R = R(x). Each y in R has degree at least 2d-24 in R by inclusion-exclusion. Consequently 2(2d-24) <= d-2, giving d <= 15.

## Reduction to order 14

A shortest odd cycle of length g in a triangle-free graph is induced and every vertex sees at most two of its points. Indeed, if an outside vertex saw at least three, all cyclic gaps would be at least two. An odd gap exists and together with the outside vertex would give an odd cycle shorter than g. Hence g times the minimum degree is at most twice the order.

At d = 15, the minimum degree in R is at least six. In the bipartite case the larger side has at least eight points. Their neighbourhoods would form an antichain of at least eight sets of size at least six on at most seven points, which is impossible. Otherwise g=5 and all vertices see exactly two cycle points. These pairs are the five neighbourhoods on the cycle. Two types can be joined only for disjoint pairs. A copy's neighbourhood is contained in that of its original cycle vertex, contradicting incomparability. Thus d=14. All degrees in R are five or six by Link.ceiling.

## Exterior loads

Let D = H minus x and R, of order 12. For w in D let S(w) be its neighbours in R and s(w) their number. Each S(w) misses at least one neighbour of **each** y in R by FaceEscape.evade applied to the triangle rxy and the point w. In addition, for each u in R there is a rainbow-on-N(u) five-colouring of R-u in which S(w) minus u misses the colour of w, by the full colouring above. For adjacent w,v in D the intersection of their supports is independent since H has no 4-clique.

We will show s(w) <= 10 and s(w)+s(v) <= 17 for adjacent exterior points. These imply total load at most 108. Indeed the maximum is at most nine, or a point of load ten has at least four exterior neighbours of load at most seven. Conversely, each y in R sees at least 13 minus its degree in R points of D. Summing shows the degree sum in R is at least 74. These counting implications are formalized in LinkLoad.lean, E628.Link.loadBarrier.

## Bipartite R

Both sides have size seven by the same antichain argument using sets of size at least five on at most six points. A vertex of degree six misses just one opposite vertex and that vertex can miss no other, by incomparability. Thus there are equally many high (degree-six) vertices on each side and every low vertex sees all high vertices opposite. There are at most two high vertices per side, since otherwise every low vertex would have at least three high neighbours, excluded by E628.Link.impossible. This also excludes the all-high case.

Each support meets each side in at most five points. If only a single point were missed on one side, that point has a non-neighbour across and this latter vertex would have its entire neighbourhood in the support. Missing none is also impossible. For adjacent exterior vertices with sum of loads at least 18, their intersection would meet both sides (at least eight incidences into each side) and have size at least four. An independent set meeting both sides has size at most three. One point misses at most two opposite, and two points missing the same two would have identical neighbourhoods. This proves both load bounds.

The degree sum is at most 74, so equality is forced, with every y in R having degree 14 in H. The total load equals 108. If the maximum is nine, all twelve have load nine, contradicting the pair bound since D has edges. Thus exactly eight have load ten and four have load seven. Every ten is adjacent to all four sevens, by minimum degree and the pair bound.

Fix a point of load seven. Its support has side sizes 5+2 or 4+3 up to exchange. In the first case every ten intersects the larger side in at least three places, so misses both points on the smaller side. These two points need at least seven neighbours in D, impossible. In the second case each ten intersects both sides of this support, so at most three of its points. This gives at most 24 incidences to the eight tens. The seven points of the support each see at least seven exterior vertices, hence at least four tens, requiring at least 28 incidences. Contradiction.

## Nonbipartite R and reproducible finite check

Here g=5 since 5g <= 28. Run Python 3.10 or later on Active28.py with assertions enabled. The optional argument --details writes audit28.json. It needs only the standard library.

1. Fix an induced pentagon on labels 0 through 4. Each other vertex has an independent set on this pentagon as its trace. Enumerate multisets of nine traces, which suffices by relabelling these nine vertices. Fill the unknown edges among them in order, trying every subset of future neighbours giving the current vertex final degree five or six. Discard triangles, degree impossibilities and comparable completed rows. One implementation uses dihedral symmetries and a dynamic order. A second uses all trace multisets with fixed index order and compares rows only at completion. They yield 254 and 1430 labelled completions respectively. Explicit permutations, checked on every adjacency, identify every completion with the same graph on residues modulo 14, adjacent at differences 5 through 9. It is 5-regular.
2. Of the 16384 supports, 12883 pass the neighbourhood avoidance test, all of size at most eleven. For each of the fourteen of size eleven choose u as the least omitted residue. Precolour N(u) in order by the five distinct colours, without loss by colour symmetry. No proper extension on R-u omits a colour on the support. This is checked both by choosing the omitted colour first and by enumerating all extensions first.
3. Among the remaining supports, test every ordered pair with sum at least 18. There are 2643844 pairs, and each intersection contains an edge. A second check considers all 70 independent sets of size at least four as possible intersections. It maximizes supports disjoint outside the proposed intersection by subset dynamic programming. The sum is always at most 17.

Both load bounds follow. The degree sum 70 contradicts the required 74. This finishes the computer-assisted argument. It does not address links of unbounded order.
