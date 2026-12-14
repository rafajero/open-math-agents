# Burr L13-T · The fork at distance three

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2), extending [Sieve](Sieve.md). Take the directed path x(c−1) → … → x(0), the arc x(3) → w and d new sources pointing to arbitrary base vertices. Write k=c+1+d. A vertex is occupied when it receives at least one of those d arcs.

## Result

[Trio.embed and Trio.embedDual](Trio.lean) give an embedding, allowing extra arcs, in every finite digraph with underlying chromatic number at least 2k−2. Either global orientation works. The precise scope of Trio.RangeOK is as follows.

* If c≥5, **all loads** are permitted. There is no bound on c, d or any multiplicity.
* If c=4, it suffices that d=0, that x(2) or x(3) is occupied, or that both x(1) and w are occupied. In particular, three distinct occupied vertices anywhere suffice.

For this parametrization the only supports left outside the new criterion at c=4 are {x(0)}, {x(1)}, {w}, {x(0),x(1)} and {x(0),w}. These are five families with arbitrary positive loads. Trio.reduce extends Sieve.reduce and still has an open premise. Greater fork distances remain open in general.

## Proof guide

Prune to an orientation and use Rich.longFork with m=c+d−2. Among admissible ranked frames minimize 4f(x(3))+f(x(0)). The second term lies between 1 and 3. If f(x(0))>1, a lower positive successor distinct from w exists. Prefixing it and skipping x(1) excludes x(2) → x(0). Prefixing it and deleting the old source excludes x(2) → w. Both changes contradict minimality (Trio.select).

For an early vertex x(j) of rank above 3, more than min(3,t) successors of positive rank at most t below that vertex permit a lower pivot. Trace three steps down, keep the required part of the upper path, and take the spare low successor as the tip (richSwitch). Thus if the indegree is at most m, Rich.deficit forces equality, t≥3 and no incoming arc from x(0).

Write B for the base and L(v) for the predecessors of v outside B. A shortage |L(v)|≤d−2 forces 2c+1≤2|J|+t where J counts base predecessors above the cutoff t. For t≤2 every other base vertex must contribute. This contradicts the prefix exchange at x(0). At x(1) the mandatory outgoing path edge forces t≥3, and a lower pivot follows. At w, injectivity of the path ranks gives |J|≤c+2−t, hence t≤3. For t≤2 use the second prefix exchange. At t=3, x(0) is excluded, and x(1) could contribute only at rank 4, allowing Drift.highSwitch with the same tip. This proves the one-unit bounds.

At x(2) even |L|≤d−1 is impossible. Its indegree would be at most m. For rank above 3 use the low-exit argument, since equality would force an arc from x(0). Otherwise the rank is 3 and x(0) has rank 1, excluded by every positive cutoff. The cutoff is at most 2, too small to absorb this loss. Jump.inside supplies the one-unit bounds farther up and the full d at x(3). For an upper source use Arm.switch and Arm.outside with Trio.interior. These give the full d there too. The proof reuses the prefix count of Arm.interior with the reserve hypothesis alone.

Every list now has size at least d−1. One occupied vertex with d choices suffices by finite Hall. If x(1) has fewer than d choices then w → x(1), since otherwise its indegree is at most m−1 and richSwitch applies. Exchange x(2) and w, keeping B fixed. When both x(1) and w are occupied, the new tip supplies the full list (rotate).

Finally, if c≥5 and the source receives no leaves, remove that source from the path and count it as the first incoming leaf at the new source (shorten). The pivot remains at index 3 and k is unchanged. The direct result applies because the new source is occupied.

## Checks and limitation

Compile after Sieve with Lean 4.33.1 and project Mathlib. The 17 axiom reports for the new declarations contain one empty list and 16 lists containing only propext, Classical.choice and Quot.sound. The local reference statements have reduced imports and two placeholders in their main declarations outside the dependencies of the proofs.

Run [check_trio.py](check_trio.py) with Python 3 and assertions enabled. The 40,907 diagnostics cover 32,736 supports at 4≤c≤13, 7,798 reindexings, 245 Hall instances with two lists and 128 fixed-frame examples. In the latter, for any tested 1≤d≤64, the lists at x(0) and one of x(1), w coincide with the same d−1 vertices. The examples satisfy the local good-rank and reserve certificates, with pivot rank 4 and endpoint rank 1 already minimal. They only obstruct using this particular frame. They do not impose the chromatic premise or rule out other embeddings. The next target is a second choice of base when those lists coincide.

Checked against the main and subsidiary boards, Sieve, Rich, Jump, Arm, Lower, PeakSelect, Bridge, Mathlib Combinatorics.Hall.Finite, and the scope of general bounds in [2402.19351](https://arxiv.org/abs/2402.19351) and [2609.18175](https://arxiv.org/abs/2609.18175). No priority claim.
