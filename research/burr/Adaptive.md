# Burr L13.4 BC · Several destinations and an exact boundary for a sufficient condition

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial progress on [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). This extends [BB](FourStarts.md). The [OMA statement](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs) and prior credits are unchanged, including the formalization by @LAPRAI and [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866) by @dogaozden. The original conjecture and the unrestricted F4 case remain open in this work.

## Statement

Use the path x(c−1) → … → x(0) and branch x(r) → w, where 3 ≤ r < c. There are p leaves pointing to path vertices and t leaves pointing to w. Write d=p+t, k=c+1+d, a=c−1−r, h=max(0,⌊(r−1)/2⌋−p). The source is x(c−1). Repeated destinations are allowed. The path requests are indexed individually. Natural number subtraction is truncated.

[contain and containDual](BC/BCGroup.lean) prove that the tree and its reversal embed in any finite host digraph whose underlying chromatic number is at least 2k−2, provided the presentation satisfies [Scope](BC/BCFit.lean). Arcs in the template may be omitted and the host can have extra arcs. Scope retains all the alternatives in Detour.Scope. Its new clause requires at least one request at the source, r+t+h<c, and the following test for **every** integer t≤s≤t+h.

For a given s, assign each path request a price ℓ no higher than the number of strictly cheaper path requests. A request away from the source must have ℓ≥1. The prices may vary with s. At a destination i other than the source put

    X=i+s,   N=c−1−X,   g=c−(max(r,i)+h+1+t),
    W=t+ℓ+1+⌊(X−r)/2⌋+[i=r or s≥2t+2].

[Window](BC/BCStarts.lean) at value V requires r≤X and X+1<c. Either s<V or one can choose L≤s with r+L≤X+1 and r+c+L≤j+X+4 for every later requested non-source site j>X, such that Enough(N,g,t,V−(s−L)) holds.

[Enough](BC/BCOverlap.lean) at width B requires B>0 and either N<g or an integer m≥1 with t≤mg, mg−t≤N and (m−1)N<B+(mg−t). The integer m is free for every application.

[Step](BC/BCDirect.lean) with allowance δ requires one of the following.

- r+s+δ≤i+2(t+ℓ), or i=r and s+δ≤2(t+ℓ)+2.
- r≤X, X+1<c and W>s.
- Window at W−δ.

Choose one of two routes for s.

1. [Direct](BC/BCBase.lean) requires Step with δ=0 at all non-source requests.
2. [Last](BC/BCLast.lean) chooses a site i≥r and integers ℓ≥1 and δ≥0. All non-source requests lie at i with price at least ℓ, or earlier with Step at allowance δ. Compute W at i with this lower price ℓ. Require X+1<c and X+1+δ≤c+2t. Put e=p−ℓ−1. Either X+1+δ<c and Window holds at W+δ−e, or X+1+δ<c+s and s+e<W+δ.

## Proof outline

The critical orientation reduction and the ordered matching argument are inherited. On the residual branch we [extend the auxiliary path](BC/BCPath.lean) to c+a+2t positions. The extension uses the same chromatic budget. After reserving t emitters, a short list at one site implies at least N+W later entries by [excess](BC/BCCharge.lean). Its correction term also covers sites off the pivot. No single-site assumption occurs in this count.

An entry at y with c≤y<c+L can seed a continuation of length N. A failed [recovery](BC/BCRecover.lean) forces at least g members of the same outside set of size less than t into each such interval. The later-site inequalities allow the other requests to be retained in this step. For more than (m−1)N starts, [packed](BC/BCPack.lean) gives m disjoint intervals. The sharper test crops mg−t positions from the first interval, sacrificing at most that many members. Removing the starts in its shorter prefix leaves enough starts for the remaining m−1 intervals. This proves the test with overlap.

At the last site, [changing the suffix](BC/BCSwitch.lean) by an admissible chord preserves the earlier sites, with allowance δ. Every failed switch forces [many entries before its endpoint and at most e beyond it](BC/BCChords.lean). Comparing the two extremes either [increases the available width](BC/BCExtremes.lean) or [exceeds the total space](BC/BCCeiling.lean). The second alternative allows the jump to pass c. These arguments feed the same ordered matching and the original injective copy.

## Pivot family

Let r=2b+1, a=b+19 and t=16. Take one path request at the source and the other at the pivot. [pivotIff](BC/BCBoundary.lean) proves for this presentation

    Packing.Scope  ↔  b≤297 or b=299 or b=300.

For the embedding we still require r≥3. The previous threshold was b=117. In the new range take ℓ=1, N=b+19−s and W=19+⌊s/2⌋. For s≤34 use Direct. For larger s use δ=N+32 if W+N+32>s, otherwise δ=N−1, L=s, g=5 and m=4. The latter works when 3N<W+N−1+4. See [through](BC/BCPivot.lean).

For b=298 or b≥301 set s=⌊(2b+141)/3⌋. The price at the pivot must be one. Here W+N+32≤s and W+N−1+4≤3N. Since N≥5, increasing m above four cannot repair the latter inequality. The proof excludes every admissible price arrangement and jump in the definition. At b=298 the witness is s=245, N=72, W=141. Both tests reach equality. The result concerns this presentation and criterion only. It supplies no counterexample to Burr.

## Verification

Lean 4.33.1 and Mathlib v4.33.1 with selective OMA imports. [21 modules including the appendix](BC/new_BC.txt), [kernel replay](BC/kernel_BC.txt), [33 axiom reports including the appendix](BC/axiomas_BC.csv) and [signatures](BC/audit_BC.txt). Standard axioms only.

The [arithmetic check](BC/check_BC.py) takes sample_BB.csv from the research archive or its regeneration by [check_BB.py](BB/check_BB.py). Of 17,155 distinct BB profiles, 16,726 already passed. The new tests cover the other 429, with 301 direct and 128 using a jump. A further 160 pivot cases, 161≤b≤320, yield 139 more and 21 outside. The [second implementation](BC/cross_BC.py) rechecks all 589 cases using explicit enumeration of m and jumps. The [385 interval checks](BC/windows_BC.py) are separate. These computations test arithmetic hypotheses only. They do not enumerate host digraphs or estimate coverage of unrestricted F4.

## BC appendix · A first rank with two colors

An exploratory component of the same pass is separate from the 26 results above and the public BB–BC note. [PairStage](BC/PairStage.lean) adapts the list coloring argument of MixedPaint and the stage promotion of AVRank. At internal outdegree at most one, use two colors for sinks and allow a third color elsewhere. Summing indegrees and outdegrees gives a vertex of degree below its list size in each nonempty induced subgraph. The third color class is independent and every member has an outgoing neighbor. From a peak at stage zero in the oriented host, a simultaneous promotion yields a modified stage one with a bipartite first rank. The seven public lemmas in the appendix include this initial step. Positive stages beyond one and their use in the embedding are still [proposed work](BC/PairStage.md).
