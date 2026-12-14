# Burr L13 · rotating a ranked path and the limit of that repair

Partial results for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Let k=c+d≥2. The target has a directed path x_(c−1) → … → x₀, c≥1, and d extra leaves pointing to prescribed positions u(z). All copies are injective and preserve arcs. The threshold is χ(D)≥2k−2 for the underlying graph of any finite digraph. Simultaneously reversing all target arcs works as well. The Lean shape condition uses a bijective relabelling taking every target arc to a listed arc.

## Two unconditional families

* [roundedBound](TurnDensity.lean) requires at least floor(2c/3) **distinct** occupied positions. This improves the previous ceiling to a floor.
* [oddBound](TurnOdd.lean) takes c=2t+2 and requires a leaf at each of 3,5,…,2t+1, counted from the sink at 0. Extra leaves at any positions are allowed. For c=12 this requires only positions 3,5,7,9,11. This is a placement condition, not a general half-density bound.

Both follow from the more general [turns and turnsDual](TurnBound.lean). The earlier JointComb case is included by extendsJoint. The conditional reduction reduceTurns retains the type of the original conjecture and the residual remains open.

## A cyclic shift with no cost in vertices

[backwards](SpineIn.lean) gives an injective path p_(c−1) → … → p₀ in a pruned orientation with

    2 indeg(p_i) + i ≥ 2k−3.

Call this a ranked path. If p₀ points to p_(c−1), start indexing at a cut a and use q_i = p_((i−a) mod c). [turnSpacing](TurnPath.lean) shows that when c≤2d+3 we can always use this closure. Maximize i+2T(i) where T(i) is the number of leaves attached at positions ≥i, and take the first maximizer a. For i≥a the new tail size is T(i)+d−T(a). For i<a it is T(i)−T(a) and the old score was strictly less than the maximum. These inequalities give the [spacing test](SpineComb.lean) in the original p coordinates. Hall assigns the leaves there. The rotated path uses the same vertex set. Its degrees need not satisfy the ranked inequalities in the new indexing.

[SharedLimit.samePathSet](TurnCases.lean) repairs the earlier 24-vertex example with the same nine path vertices. The new order from source to sink is 3→2→1→0→8→7→6→5→4. The previous four requests at indices 5,6,7,8 now use leaves 12,9,10,11 respectively.

## The missing closing arc as a counting advantage

[TurnTest](TurnCount.lean) has two modes. For any nonempty set J of requests put e=d−|J|. For a nonempty subset S of its requested indices put b=|S|. Count losses L as follows.

* For i in S, count one if i>0 and i−1 is outside S. The path already orients that pair away from i.
* In broken mode also count the pair from index 0 into c−1 as unavailable if c−1 is in S and 0 is outside S. Count a pair only once.

The test passes if for each J there is a requested i≤2e+2 or some S as above satisfying

    sum over S of ceil(i/2) < b(b+1)/2 + be + L.

If the external predecessors of J number at most |J|−1, the ranked inequalities force at least c+e−ceil(i/2) internal predecessors at each requested i. The total over S is at most b(c−b)+b(b−1)/2−L. This contradicts the test. The single-index alternative uses the forced outgoing path edge, or the full rank bound at 0.

[onLine](TurnCount.lean) proves Hall under the corresponding exclusions. For the full embedding it suffices to check **broken mode alone**. If the path closes, use the cut above. In the sparse case c>2d+3, [lastLoad and fromTest](TurnCases.lean) show that the final index c−1 must be unoccupied, so the two modes agree on all requests. No cycle hypothesis is required.

### Numerical consequences

For the floor bound, take the b distinct indices requested in J. If the scalar test fails, the smallest index is positive and L≥1. Pair each odd index with its even predecessor or charge it to a loss. Thus twice the number of odd indices is at most b+L. Also twice the index sum is at most b(2c−b−1). Since the entire support has size at most b+e, the floor hypothesis gives 2c≤3b+4e+2. Combining the bounds yields the strict inequality above.

For the odd family, if the scalar test fails then every requested position exceeds 2e+2. The first e required odd positions are therefore missing and consume all e omitted leaves. Necessarily e<t and all remaining required positions belong to J. Each loses the preceding even index, and the top position loses index 0 as well. For these b=t−e positions the sum of ceilings is b(b+1)/2+be+b. The extra loss gives strictness. This explains why the rotation matters.

## Sharpness for the ranked-path procedure (written argument)

Suppose broken mode fails on J. Write U for its distinct indices. Build a tournament of order 2k−2 containing the path, forcing also the arc from c−1 to 0. Failure implies all indices in U exceed 2e+2, so c≥4. For each i in U make c+e−ceil(i/2) requests for distinct unordered internal pairs incident with i that can be oriented into i. Exclude already forced outgoing pairs. For any subset S of U, the union of eligible pairs has size exactly b(c−b)+b(b−1)/2−L. Failure of the strict inequality means this suffices for the total demand of S. Hall assigns pairs, which we orient toward the corresponding positions. Complete all remaining pairs respecting the forced arcs.

Choose the same |J|−1 external vertices to point into each position in U. Every other external vertex receives an arc from every position in U. Send all external vertices into all path positions outside U. The degree inequalities hold, but Hall fails on J and there is no closing arc for a nontrivial shift. Make the exterior transitive. It and position 0 contain a transitive tournament of order at least k, so the tree still embeds elsewhere.

This gives a limit for guarantees based on an arbitrary ranked path and its cyclic shifts alone. It does not rule out a different ordering, exchanging vertices or selecting a better path from the outset. This converse is an informal proof. The Lean results above are the sufficient direction.

## Verification

Use Lean 4.33.1 with the reduced imports from [Shared](Shared.md), then compile TurnPath, TurnCount, TurnBound, TurnCases, TurnDensity and TurnOdd in order. Twenty declarations were checked with #print axioms, all using only propext, Classical.choice and Quot.sound or a subset.

Run [verify_turn.py](verify_turn.py) with Python 3. It tests the same 11,201 nonempty profiles as the previous batch, with loads 0–2 for c=2–7 and 0–1 for c=8–12. JointTest accepts 8,490. The fixed-path count accepts 8,888. The new test accepts 9,452. These are sufficient-test counts for labelled profiles. Of the 962 additional acceptances, 398 come from the refined count and 564 use closure. In each of the latter cases the script constructs a blocked path and verifies a rotated copy. For all 1,749 rejections it constructs an obstruction to both the fixed placement and nontrivial cyclic shifts, and checks an alternative transitive copy. It also rotates all 50 earlier examples on 24 through 1,004 vertices, keeping their original path vertex sets.

The next target is an exchange using a vertex outside a blocked path when the closing arc is absent. Concentrated leaves, mixed directions and branching are still open in general.
