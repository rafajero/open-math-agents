# Burr L13-U. Forks at or next to the source

This is a partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), extending [Trio](Trio.md). Use a spine of c vertices with arcs x(i+1) → x(i), one extra arc x(r) → w, and d distinct new leaves pointing to any of these c+1 vertices. Write k=c+1+d and a=c−1−r, the number of spine arcs from the source to the fork. A vertex is occupied if at least one of the d leaves points to it.

## Theorem

[Chord.embed and Chord.embedDual](Chord.lean) give a copy in every finite digraph of underlying chromatic number at least 2k−2, allowing extra arcs. The same conclusion holds upon reversing all tree arcs. For r≥3 the new criterion is the union of these cases.

* r=3 with arbitrary a and arbitrary leaf placement. This settles all five supports that were missing at c=4.
* a=0 or a=1 with arbitrary r≥3 and arbitrary leaf placement.
* a=2 with r≥3 and the spine source unoccupied.

There is no upper bound on the number of leaves per allowed vertex. The earlier cases r=1,2 and the other earlier sufficient criteria remain available. Chord.reduce retains a residual premise. In this parametrization the new criterion still leaves r≥4 with a=2 and an occupied source, and r≥4 with a≥3, subject to earlier results. This does not settle Burr's conjecture.

## Why the ranks work

First orient each host edge once, using Density.pruneHost. Put m=c+d−1. Mark vertices with positive integer ranks f. A vertex of rank above one has an outgoing arc to the previous rank. Let P(t) consist of vertices of rank zero or greater than t. Put F(t)=t for t≤2 and F(t)=t+1 otherwise. Each marked v has a cut t≤s below its rank satisfying

    2 |N⁻(v) ∩ P(t)| + F(t) ≥ 2m+1.

Stage.grow preserves earlier certificates. At each stage maximize the rank sum. An unmarked vertex with an affordable outgoing rank could be enrolled. Ties above the frozen levels can be broken by increasing the tied vertex and its dependent successors in the reverse rank relation. The rank sum is bounded because the descending paths are simple.

Choose a pivot x with arcs to distinct y and w, where r≤f(y)≤f(w) and either f(x)=0 or f(y)<f(x). When a=0 take s=r if x(r) is unoccupied, and s=r+1 otherwise. Only the first choice permits a rank-zero pivot. If no such pair exists, a vertex above r can send to another above r only one rank down. Two colors suffice above r by parity. In the rank-zero mode an unmarked vertex can see at most one high outgoing neighbor. The proof of pair combines these color bounds with the unmarked degree inequalities by biPaint, contradicting χ≥2m+2.

For a=1 and r≥4 take s=r+2. Require a marked pivot with a parent b of rank above r, with b → x. Either b has rank above x or no arc into b comes from a higher rank. Call such pivots ready. Above r the vertices that are not ready form an independent set, since an arc between them would make its target ready. In the absence of the required pair, arcs between ready vertices above r descend by one rank. One color for the independent set and two parity colors now suffice (liftPair).

## Counting external predecessors

Minimize f(y) among the allowed pairs. Starting at y, repeatedly choose the lowest ranked successor that still permits the required number of descending steps. The path is injective and avoids w. For an ordinary position i below r with rank H, a later position j below r that sends to i must be its immediate neighbor or have j>H. The pivot cannot send a nonconsecutive arc to i if H≥r. An earlier vertex sending to a higher or equal rank has rank at most r, since otherwise it and its one-rank-lower neighbor would provide a better pair. Its immediate predecessor on the spine makes it ready when that is required.

Count inside the base consisting of positions 0 through r and w. For the tip and a marked pivot, at most 1+max(0,r−t) internal senders survive the cut. For position i below r, earlier senders number at most

    min(max(0,i−1), max(0,min(r,H−1)−t)).

Add at most 2+max(0,r−H) other senders. For a=1 the parent b cannot lie on this descending path. The pivot cannot send back to b. Any earlier sender to b has rank at most r by the parent condition and the minimality argument. Thus the parent has the same bound as the tip before adjoining b.

Subtract these counts from the certified indegree. In the source case all requested lists have size at least d−1. When the pivot is unoccupied every requested list has size at least d, and otherwise the pivot supplies a full list. With one parent use the same budget with d+1 in place of d for the shortened spine. Adjoining b costs at most one choice from each list, leaving at least d−1 choices and a full list at b. An occupied b suffices for finite Hall. If b is unoccupied, count it as an extra leaf pointing to the pivot. Applying this reindexing once more yields the case a=2 with an unoccupied source. The earlier Trio.three handles r=3 and c≥5.

## Scope of the checks

Compile after Trio with Lean 4.33.1 and the project Mathlib. The same 25 declarations were checked in separate modules and in this file. Every axiom report is contained in the standard set propext, Classical.choice and Quot.sound. The two local reference statements have reduced imports and placeholders in their main declarations. Neither placeholder occurs in these dependencies.

Run [check_chord.py](check_chord.py) with assertions enabled. Its 144,187 finite diagnostics include 261 special bounds, 82,173 ordinary bounds, 729 high-rank edge patterns, 60,960 supports and 64 local obstructions. The tests are independent checks of the calculations and the criterion.

A second parent cannot be obtained just by repeating Parent. Take the consecutive ranks 1 through r+3 with all one-step descending arcs and add the arc from rank r+1 to rank r+3. Use ranks r+1,r,r+2,r+3 for x,y,b,w respectively. The sole high predecessor of b is w. Even private rank-zero sources meeting the reserve inequalities cannot provide another high predecessor. The collision is local. These examples do not meet the chromatic hypothesis. A further step should select the upper path and the spare exit simultaneously.

Reviewed the main board, the relevant subsidiary boards, the preceding Wide, Rich, Arm, Jump, Sieve and Trio arguments, Mathlib Combinatorics.Hall.Finite and the general bounds in [2402.19351](https://arxiv.org/abs/2402.19351) and [2609.18175](https://arxiv.org/abs/2609.18175). No priority claim.
