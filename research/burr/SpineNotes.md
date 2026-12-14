# Burr P02.1.4-L13 · directed spines

Partial results for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). The host D is any finite digraph whose underlying simple graph has chromatic number at least 2k−2. Copies are injective and preserve arcs. Extra arcs are allowed. Both results also hold under reversal of all target arcs. The general problem remains open.

## A path with incoming branches

[Spine.bound, embed and dual](SpineBound.lean) use the following data, with k=c+t+d+b.

* Start with a directed path x₀ → … → x_{c−1}, c ≥ 1.
* Each of t ≥ 1 additional sources pᵥ points to x_{a(v)} and to one or more private leaves. There are b private leaves in total. The map w assigning each to its source is onto.
* There are d more leaves pointing directly to arbitrary path vertices x_{u(z)}.
* For each 0 ≤ i < c, at least i sources attach at positions strictly before i (Front). The equivalent tail bound is #{v : a(v) ≥ i} ≤ t−i. This allows gaps after an initial surplus.

Fits requires a bijection from the target labels to these vertices taking every target arc to an indicated arc. There is no bound on the number of leaves per source.

Two consequences illustrate the scope.

* [seven](SpineBound.lean) gives p→x→q←v, p→u and v→y,z in **every** host with χ ≥ 12. This resolves the specific tree in [the earlier obstruction](MixedNotes.md) by allowing x to move.
* [growing](SpineExamples.lean) takes one source with one private leaf at each position. For every n ≥ 1, χ ≥ 6n−2 suffices for this 3n-vertex tree. Exactly the first n−1 path vertices have both an incoming and an outgoing arc.

### The rank argument

[SpineRank](SpineRank.lean) works with a set S, a load h and threshold T. Positive ranks f(v) are allowed only in S and must satisfy h(v)+f(v)>T. A rank j>1 must have a predecessor of rank j−1. Any rank at least c traces a simple c-vertex directed path satisfying h(xᵢ)+i ≥ T. Otherwise all ranks are bounded and we maximize their sum.

A zero y in S has h(y)<T, since we could give it rank one. For an arc x→y with x positive and y in S of rank zero or f(x), we must have h(y)+f(x)<T. Otherwise raise y to f(x)+1 and raise by the same increment all vertices reachable from y by old positive steps j→j+1. These steps avoid x and preserve the witnesses for all unchanged vertices. Thus positives are properly coloured by rank minus one. Positive predecessors of a zero y use at most T−1−h(y) colours. The argument allows cycles.

### Finding the path

Put m=k−2. Prune loops and choose one direction per adjacent pair. Take a critical set Z of minimum degree at least 2m+1. Using [pool](MixedSelect.lean), take a maximal set F such that each nonempty U ⊆ F of size at most t has a member with at least b+d+c successors outside U in the host. Write D₀=b+d+c−1. Outside F, outdegree outside F is at most D₀ and total outdegree is at most D₀+t−1=m. Thus vertices of Z outside F have indegree at least m+1.

[SpineSelect](SpineSelect.lean) uses h(v) equal to the indegree from F. It finds a path either in Z outside F with threshold t or in F with threshold t+d+c−1. Otherwise [SpinePaint](SpinePaint.lean) uses at most c−1 colours per set of positives. Zeros inside F have indegree there at most t+d+c−2 and can be coloured with 2(t+d+c−2)+1 further colours. These palettes fit into 2m+1 since c≤t+1≤b+1. At each remaining zero y, charge twice its successors outside F, its neighbours in F, and the colours on its positive predecessors outside F. The total is at most

    D₀ + m + h(y) + (t−1−h(y)) = 2m.

The [list extension lemma biPaint](MixedPaint.lean) would colour Z with 2m+1 colours, a contradiction.

### Two matchings

[SpineMatch](SpineMatch.lean) first matches sources and direct leaves. For a path outside F, a nonempty subset of source requests with earliest position i has at most t−i members and at least t−i options in F. A subset containing a direct leaf has at least m+1−(c−1) ≥ t+d choices. For a path in F, deleting the other c−1 vertices leaves at least t+d−i options for the earliest request at i, again enough by Front.

[SpineFinish](SpineFinish.lean) then matches private leaves. If a nonempty set of requests touches sources U, expansion gives at least b+d+c choices outside U at one such source. At most c+d+t−|U| further vertices are occupied. The remaining b−t+|U| places suffice since every source outside U owns at least one private leaf. Both steps use Hall's theorem.

[DeepPair](DeepPair.lean) and [DeepSelect](DeepSelect.lean) also give a separate two-position selection argument for r>0 and s≥0 sources, d=0 and b≥r+s. If selection fails, vertices outside F with at least r+s predecessors in F cannot point to any outside vertex with at least s predecessors in F. They form an independent set and cost only one extra colour at a vertex below the latter threshold. The longer path proof is independent of this special case.

## A path with direct leaves only

[Spine.comb and combDual](SpineComb.lean) use the opposite indexing x_{c−1} → … → x₀. The d leaves point to x_{u(z)}, k=c+d ≥ 2. At every occupied index i assume

    i ≤ 2 + 2 · #{z : u(z) < i}.

[SpineIn](SpineIn.lean) applies ranks to reversed arcs, with load twice the original indegree and threshold 2m+1. A zero pays twice its indegree plus at most 2m minus twice its indegree in positive successor colours. Colour extension forces a path satisfying 2 indeg(xᵢ)+i ≥ 2m+1. At i>0 neither xᵢ nor x_{i−1} is an in-neighbour of xᵢ. The displayed spacing bound therefore gives enough external predecessors for all requests at indices ≥ i. At zero all d fit. Hall applies at the least requested index.

[Limit.shortfall and another](SpineExamples.lean) show why that path estimate alone cannot remove the spacing condition. In a tournament on 12 vertices take c=5 with both leaves at index 3, just one beyond the bound. The path 4→3→2→1→0 passes every rank inequality, but 3 has predecessors 0,1,4,5, leaving only 5 available. The path 9→8→7→6→5 works with leaves 10 and 11 at 8. This obstructs extending the first placement only.

## Residual and checks

[viaResidual and restricted](SpineRemaining.lean) prove both directions between the original statement and its restriction to oriented trees having a directed two-edge path and lying outside the earlier Hub case and both families above in both orientations. This uses [L12 and the previous L13 reduction](MixedRemaining.lean). The residual is an explicit open hypothesis. A next test is to reroute a path at the first spacing violation while preserving the other requests. Changes of direction and branching among mixed vertices are further obstacles.

Lean 4.33.1 with reduced imports, 37 declarations checked with `#print axioms`. Only propext, Classical.choice and Quot.sound occurred. Start with the [previous build](MixedNotes.md) through MixedBound and MixedRemaining. Compile DeepPair then DeepSelect for the separate pair argument. Compile SpineRank, SpinePaint, SpineSelect, SpineMatch, SpineFinish, SpineBound, SpineIn, SpineComb, SpineExamples and SpineRemaining in order.

Run `python3 verify_spine.py` with [verify_mixed.py](verify_mixed.py) alongside. The 34,304 records comprise all 32,768 labelled tournaments on six vertices for the smallest tested branch profile, 128 samples for each of four other profiles, 256 samples for each of three direct-leaf profiles and 256 variants of the local obstruction with successful alternative placements. These finite tests supplement the Lean proofs.
