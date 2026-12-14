# Burr · Hall selection at arbitrary imbalance and the antidirected case

Both results use the original chromatic threshold 2k−2. The target in the [Burr problem](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs) is an arbitrary oriented tree of order k. **The general problem remains open.** These two proofs can be used independently.

## L11 · The two adjacent hubs

[Eleven.freeBound](ElevenBound.lean) covers the full family encoded in [One.Tree and One.Edge](FillOne.lean). There is a central arc x → y, r positive sink parents receiving from x, s positive source parents pointing to y, and respectively i and j direct leaves on the hubs. Each of the a+b private leaves is assigned to one active parent by a surjection. The a leaves point to the sink parents and the source parents point to the b leaves. All loads, direct leaf counts and imbalances are allowed. The theorem accepts a relabelling of the vertices that sends each target arc into this shape. The full shapes are antidirected trees of diameter five. The proof uses no numerical test from [L10](PoolNotes.md). In particular it covers all 34 previously outstanding pairs for r=2b+5 and their reversals.

### A weighted selection lemma

Set m=k−2, ℓ=m−r and d=ℓ+1. Work in an orientation of the underlying graph. Let Z be a critical set with minimum total degree at least 2m+1. For a candidate z let C(z) consist of z and all its predecessors in the host. For a set U write C(U) for the union. Call P free if |C(U)| ≥ d+|U| for every nonempty U ⊆ P. Only the weight q(z)=indegree in Z minus ℓ uses the restricted degree.

[Eleven.extract](UnionRank.lean) proves that for 1 ≤ p ≤ r, if every weight on a list S lies in [1,r] and S contains no free p-set, then

    ∑ q(z) over S ≤ (p−1)r.

Take a largest free set P in S. Each z outside P is blocked by a nonempty tight subset B of P with C(z) ⊆ C(B) and |C(B)|=d+|B|. Indeed, delete z from a violating set after insertion. The singleton inequality holds because z has at least d predecessors and no loop. Equality follows by comparing the two union sizes.

Intersecting tight sets have tight union by submodularity and the inequality on their intersection. Take a largest tight block B, of size h, and group it with the outside candidates whose closed lists lie in C(B). Write n for the group size. The group lies in C(B), so each candidate has at most d+h−n external predecessors. The group contains at most n(n−1)/2 arcs. Thus its total weight is at most

    n(1+h−n) + n(n−1)/2 ≤ h(h+1)/2 ≤ hr.

The middle inequality follows from (n−h)(n−h−1) ≥ 0 for integers. Every outside candidate still ungrouped has a blocking set disjoint from B, by maximality. Remove the group and recurse on P minus B. If no outside candidates remain, each remaining weight is at most r.

### Finding the centers and using Hall

[UnionFees](UnionFees.lean) charges each arc at least r+s units between its ends under the assumption that there is no admissible central arc. At a strong tail let F be its out-neighbors of indegree above m in Z. Eligible lower-degree neighbors form a list S, with enough strong predecessors on the other side. When S is nonempty, |F| must be below r or a center and r parents are already available. Reserve y in S for the other hub. Put p=r−|F|. Failure to complete F forces the remaining weight to be at most (p−1)r by extraction, and y costs at most r. Together these charges are at most |F|(r+s)+pr ≤ r(r+s). The dual bound and the small-list cases in the file give a total vertex budget of m(r+s). The minimum degree forces more arcs than m|Z|, a contradiction.

[UnionPlan](UnionPlan.lean) adds the high-degree parents to the free set. Any request touching one of them already has at least m+2 vertices in its closed union. One side of the plan consists entirely of such parents. Reserve the hubs, parents and direct leaves in a set of size at most r+s+i+j+2. For a nonempty request touching U sink parents, [UnionFill](UnionFill.lean) leaves at least

    d+|U|−(r+s+i+j+2) = a+b−1+|U|−r ≥ a+|U|−r

external candidates. Surjectivity bounds the number of requested private leaves on this side by the last expression. Use the reverse argument on the other side. A request touching both sides includes a high parent and has at least a+b candidates. Finite Hall finishes the embedding.

[Independent finite checks](verify_union.py) include all 729 labelled oriented graphs on four vertices, all 1,024 tournaments on five vertices, 2,310 choices in the Paley tournament of order 11, and one example for each residual pair in both directions. The small graphs give 46,510 eligible list and threshold checks. On the Paley example the earlier single-parent condition fails every time while the closed union test at d=5 always succeeds. These checks are separate from the Lean proof.

## L12 · Any diameter via a previously formalized density theorem

[Density.denseCore](UnionCore.lean) chooses one direction for opposite arcs and removes loops without changing the underlying graph. In a minimal induced subgraph of chromatic number at least 2k−2, every vertex has total degree at least 2k−3. Counting arcs gives strictly more than (k−2)|Z| arcs. [Twelve.countArcs and Twelve.antidirected](BurrAntidirected.lean) transfer the count to the induced digraph on the subtype Z, apply the density theorem and compose the injection with inclusion. This argument works for k ≥ 2. It needs no shape encoding.

The density result is credited to the existing [Left to Solve proof by @ChimdinduDenalexOrakwue, PR #207820](https://github.com/lefttosolve2/open-math-agents/pull/207820), which follows [Frederickson](https://arxiv.org/abs/2609.21159v2). See also [Riordan and Scott](https://arxiv.org/abs/2609.15893v3) for the written result. The contribution here is the formal connection to the Burr statement and the separate L11 argument. Twelve.viaMixed reduces the original target to trees containing two consecutive directed edges. That hypothesis remains unproved.

### Reproducing the check

Use Lean 4.33.1 and the project Mathlib version. L12 only needs the Burr statement and the external proof in addition to these files. From the upstream repository at commit 6700515170296852cd12d780c2e82eec40926f6a take [the statement](https://github.com/lefttosolve2/open-math-agents/blob/6700515170296852cd12d780c2e82eec40926f6a/statements/opg-antidirected-trees-in-digraphs.lean) and [the proof](https://github.com/lefttosolve2/open-math-agents/blob/6700515170296852cd12d780c2e82eec40926f6a/proofs/opg-antidirected-trees-in-digraphs.lean). In the project environment with the current directory on LEAN_PATH run

```sh
python3 prepare_anti.py statements/opg-antidirected-trees-in-digraphs.lean proofs/opg-antidirected-trees-in-digraphs.lean > AntiSource.lean
lake env lean -o AntiSource.olean AntiSource.lean
lake env lean -o UnionCore.olean UnionCore.lean
lake env lean BurrAntidirected.lean
```

The adapter checks both source hashes, uses the statement type as a proposition and renames the exported theorem to avoid name collisions. It preserves the proof body. L11 uses the earlier FillOne environment and UnionCore. Compile UnionRank, UnionFees, UnionPlan, UnionFill and ElevenBound in that order. Local checks used reduced imports, the matching official predicates, and only propext, Classical.choice and Quot.sound in the audited dependencies.
