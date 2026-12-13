# Burr L10 · Reserving parents for arbitrary excess

This is a partial result for the Burr problem. It concerns antidirected trees with two adjacent hubs. Write x → y for the central arc, P for the r active parents receiving from x and Q for the s active parents pointing to y. Let a private leaves point into P and let Q point to b private leaves. Both r and s are positive, and any number of leaves directly on either hub is permitted. The coding in One.Tree and One.Edge has a surjective map d from the private leaves to their parents.

## A local theorem for all c

[Pool.lean](Pool.lean), Ten.pool. In any oriented graph, given a set S of at least 2b + 2^c candidates and r ≤ 2b+c, one can pick y and r distinct other vertices P in S. Every nonempty U in P has some z in U with at most b incoming arcs from U together with y.

At c = 0 a subset U has average internal indegree at most (|U|−1)/2, so a vertex of indegree at most b−1 suffices whenever U is nonempty. At c+1 take exactly 2b+2^(c+1) candidates. One z has at most b+2^c−1 predecessors among them. Keep z as a parent, discard all but at most b of its predecessors and remove z from further selection. At least 2b+2^c candidates remain for r−1 parents and the hub. Any request containing z can use z as witness. Other requests use the induction hypothesis. Zero parents is immediate.

## From local choices to the chromatic bound

[PoolFees.lean](PoolFees.lean), [PoolPlan.lean](PoolPlan.lean), [Excess.lean](Excess.lean). For r=2b+c and c>0, Ten.through proves the exact 2k−2 bound under the sufficient condition

    c (2b + 2^c − 1) ≤ (b+1) (2b+c+s).

The dual statement interchanges r and s, and a and b. The ambient digraph has no additional hypothesis. The opposite side of the inequality test is automatic because s≤b and r≤a. Ten.squareBound gives the simpler sufficient condition c 2^c ≤ b². Ten.anyExcess also covers b≥2^c.

In the critical core put m=k−2. On the large side, candidates of indegree above m−r+c are strict. Eligible candidates in the next c levels cost c units each. If the latter list reaches 2b+2^c, use Ten.pool. If at most b strict positions are missing, the mixed list works when there are enough candidates for the hub and remaining positions. Indeed, failure on a nonempty U of size u would imply u (2b+2c+1−u) ≤ 2c min(u,b), impossible both for u≤2b and for 2b<u≤2b+c. With at least b+1 positions missing, their (b+1)(r+s) units cover the whole boundary list by the displayed condition. The rest of the argument reuses the Hall allocation in One.fillOne.

At c=5, Ten.fiveExact characterizes this sufficient condition for 1≤s≤b. It holds for b≥10, for b=9 and s≥2, and for b=8 and s≥6. The 34 other pairs are outside this certificate. They are not counterexamples to Burr.

## Why the uniform local test alone can be expensive

The following counting argument is informal. Fix b=1. A successful P would admit an ordering obtained by repeatedly removing a vertex having at most one incoming arc from the remaining parents, even ignoring y. In a uniform random tournament on n vertices, fix an ordered r-tuple. With j later vertices, at most j+1 of the 2^j incident orientations are allowed. These sets of edges are disjoint between steps. Thus the expected number of qualifying ordered tuples is at most

    n^r r! / 2^(r(r−1)/2).

For r=64 and n=65536 this is below one. More generally, for n=floor(2^(r/4)) and sufficiently large r, the estimate r!≤r^r gives the same conclusion. Hence a polynomial candidate count alone cannot guarantee this particular local test over arbitrary oriented graphs. This leaves open methods using the actual external neighborhoods, additional structure of the critical core, or a different central arc.

[verify_pool.py](verify_pool.py) checks the numerical inequality at r=64, enumerates the c=5 budget cases through b=10, and tests the construction for b=1, c=5 on 32768 orientations of K34 varying the fifteen pairs inside the first six vertices. This finite exercise only tests the local procedure.
