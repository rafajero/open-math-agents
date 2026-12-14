# Burr · an incoming chain of arbitrary length at one fork

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), following [Chord](Chord.md). The main conjecture and the unrestricted single-fork family remain open in this work.

## Statement

Let the spine have c vertices x(c−1) → … → x(0). Add x(r) → w and d distinct new leaves, each pointing to any of the c+1 vertices, including w. Write a=c−1−r and k=c+1+d. The spine source is x(c−1). The host is any finite digraph with underlying chromatic number at least 2k−2. Extra arcs are allowed.

[Ascent.embed and embedDual](Ascent.lean) give an embedding in either global orientation for r≥3 under the following alternatives.

* r=3 or a≤2, with arbitrary leaf placement. The new case here is a=2 with an occupied source.
* a=3 if r≥7 or the source receives no leaf.
* a=4 if r≥7 and the source receives no leaf.
* For any r≥4 and a≥2 the individual loss test below suffices. No bound on the arm length is used in its proof.

The earlier results for r=1,2 are unchanged. Ascent.reduce adds the exclusions to Chord.reduce. A proof of its remaining premise would still be needed for Burr.

## Individual loss test

Write H(t)=max(0,⌈t/2⌉). Each leaf inherits a nonnegative integer loss L from its target.

* At x(i) for i<r, put B=max(0,i−1) and U=min(B,a−1). Use L=H(max(B+U+2−r, 2U+a+2−r)).
* At x(i) for i≥r, put e=0 for i=r and e=1 otherwise. Use L=H(max(r+a+2e−i−4, r+4a+2e−2i−3)).
* At w use L=H(2a+1−r).

Sort the d losses in nondecreasing order. It suffices that the entry in each position j is at most j, numbering from zero. Equivalently, every leaf has at least L leaves with strictly smaller loss. Equal values cause no ambiguity because the first position of a tie is the binding one. The Lean predicate Schedule permits any witnesses satisfying these inequalities and the corresponding upper bounds.

Uniformly L≤N=H(max(a−1,3a−r,4a−r−3)). Thus N leaves with zero loss suffice. Moreover Ascent.slack proves the oriented-host fit with completely arbitrary placements under the stronger chromatic hypothesis 2k−2+2N. The extra colors are unnecessary for the exact cases above. For a=2, and for a=3 with r≥7, N=1 and the source has loss zero. If it is unused, move the source into the leaf set and shorten the spine. This preserves r and k.

## Proof outline

Stage uses a rank f on vertices. Each positive rank above 1 has a descending out-arc of step one. Write m=c+d−1 at the exact threshold, H for the vertices of rank greater than r and P(t) for rank zero or greater than t. A marked vertex v has a cut t≤r below its rank with

    2m+1 ≤ 2 |N⁻(v) ∩ P(t)| + t + [t=r] C(v).

The surcharge C(v) is bounded by 2a+1 and by the number of high out-neighbors. For every b between 0 and a it is also bounded by b plus the number of high out-neighbors that end a simple b-edge directed path inside H avoiding v. Take the minimum. All these bounds are monotone under enlargement of H.

Maximize the rank sum among stages. A high arc x → y with f(x)≤f(y) forces a descending unit-step path from y back to x. Otherwise raise x and every vertex depending on it along unit steps. This is forceWalk.

A candidate consists of two exits x → y and x → w with r≤f(y)≤f(w), f(y)<f(x), and an incoming chain of a edges at x with strictly increasing ranks going backwards, disjoint from w. Suppose no candidate exists. Give each high vertex its maximum length of such a chain, truncated at a. Use its depth as a color if shallow, and a plus its rank modulo a+1 at depth a. Shallow adjacent vertices have unequal depth by extension or forceWalk. At a deep vertex any high exit other than a descending unit step must lie on every witnessing chain, or one gets a candidate. For a chord to another deep vertex all intermediate vertices are deep, so each step to that vertex changes rank by one. The nonzero rank gap is at most a. This proves the high coloring with 2a+1 colors.

Give the low positive ranks r separate colors. At an unmarked vertex v, exits of depth less than b cost at most b high colors and the remaining exits witness the b-edge paths avoiding v. The high color count is therefore at most C(v). The stage extension inequalities and biPaint extend this to a coloring with 2m+1 colors, a contradiction. Thus branch forces both the entire chain and the separate exit, for any a.

Minimize f(y) over candidates and continue downwards through the least ranks that let the path finish. A high sender x(i) below the fork can only send upwards by at most a positions. An exit beyond those positions would give a better pair by using the next a vertices as its incoming chain. This also bounds the high outdegree there by a and prevents a high arc to w from below the fork.

Count the senders surviving cut t within the chosen base. Below the fork, a target of rank less than r has at most c−t such senders. Otherwise it has at most min(B,r−t+U)+a+2. Above or at the fork the bound is min(i−1,r−t+a−1)+c−i−1+e. At w it is c−t. Subtracting from the certified indegree gives at least d−L external predecessors per leaf. For any nonempty subset choose a leaf of least loss. At least that many leaves lie outside the subset, giving Hall's inequality for the union.

## The remaining obstruction

Ascent.missingSource proves a necessary condition. If the source has fewer than d−n external predecessors then for every b≤a at least r+3+2n−b of its high out-neighbors end simple b-edge paths in H avoiding the source. The paths need not avoid each other. Ascent.missing gives the corresponding bound for other upper positions when the ordinary cut estimate suffices.

The finite fixtures in [check_ascent.py](check_ascent.py) explain why retaining one frame is risky. For r=4, a=3 use spine ranks 1 through 8, tip rank 9, and extra arcs x(4) → x(7), x(5) → x(7), w → x(7), x(6) → w. Add six rank-5 exits from x(7) pointing to x(3), with w also pointing to the first. Add 15 rank-10 predecessors of w. Each marked vertex has m+1 private unmarked predecessors except x(7), which has d−1.

With only the raw outdegree bound the source pays 7. The refined charge drops to 2, excluding that witness. Now attach a private incoming three-edge path to each of the six exits, with ranks 6,7,8 and the same private predecessors. The refined charge is again 7 and the source has just d−1 external predecessors in the chosen frame. The rank sum is maximal. Private sources cannot be marked, and a rank is bounded by the number of vertices of a simple directed path starting there. Rank 9 at w forces the unique nine-vertex path from w. A smaller rank loses at least 15 units at the attached predecessors, more than any possible gain elsewhere. The script checks the path bounds.

These examples have an explicit coloring below the required threshold. They obstruct only the local inference about this frame. The reinforced graph itself admits a different copy even with all d leaves on the source. In increasing position order use x(1), x(2), x(3), the first exit, x(7), w, x(4), x(5), with the second exit as tip. A useful next goal is to turn the forced exits into a change of pivot that repairs a deficient family of lists simultaneously. Cases with all leaves on the source were already known separately.

## Reproduction

Compile Ascent.lean after Chord with Lean 4.33.1 and the project Mathlib. The 46 axiom reports agree across 11 modules and the consolidated file. All are subsets of propext, Classical.choice and Quot.sound. The two local reference statements use reduced imports and contain placeholders in their main declarations outside these dependencies.

Run python3 check_ascent.py with assertions enabled for 363,548 diagnostics. These include 53,625 high-rank patterns passing the consecutive-chain pin test, 112,959 cut bounds, 196,836 nonempty unit-load supports and 128 local examples. With 7≤c≤13, 4≤r≤c−3 and one leaf per chosen destination, Chord.eligible covers 16,249 supports and Ascent.eligible covers 99,770. This compares just those two sufficient tests. Other earlier criteria can overlap either class.

Reviewed the main and subsidiary boards, Chord, Trio, Rich, Wide, Arm, Sieve, Mathlib Combinatorics.Hall.Finite and the abstracts of [2402.19351](https://arxiv.org/abs/2402.19351) and [2609.18175](https://arxiv.org/abs/2609.18175). No claim of bibliographic priority.
