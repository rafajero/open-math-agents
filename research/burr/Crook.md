# Burr L13-Q · A shorter arm, a backward arc and adjacent destinations

Partial results for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). Let the base be the directed path x_(c−1) → … → x_0 and one extra arc x_r → w, with 1 ≤ r < c. Write a=c−1−r. Attach d further vertices, each sending one arc to a prescribed base vertex. Put k=c+1+d. In every result the host is an arbitrary finite digraph whose underlying simple graph has chromatic number at least **2k−2**. The embedding is injective and may have extra arcs. The results include the global reversal.

## Results

- **Crook.uniform** in [CrookLoads](CrookLoads.lean). For l leaves entering x_r and t entering w, with d=l+t, it suffices that **a ≥ 2r−2**. Both loads are arbitrary. [Drift](Drift.md) required a ≥ 3r−3 for its uniform result. When l=0, Crook.tipWide already works for a ≥ r. When t=0, [Relay](Relay.md) works for every a.
- **Crook.witness** and **Crook.small** in [CrookSeries](CrookSeries.lean). For l=t=1, every 3 ≤ r ≤ 14 and a ≥ 10 works. In particular the old r=14, a=10 obstruction to one choice of pivot is resolved for all hosts. It has c=25, k=28 and threshold 54. The theorem is about every host at this threshold. The finite 143-vertex example from Relay is a separate diagnostic.
- **Crook.family**. Put B=⌈r/2⌉. For r≥3, t=1 and l≥1, the three inequalities l+B≤a, 2B≤a+1 and 8B≤2a+7l+r+19 suffice, even for unbounded r. The more general test is Crook.Bounds in [PeakSeries](PeakSeries.lean). **Crook.oneTip** allows all l when r≥3, a≥r and 3B≤a+8.
- **Lower.embedMixed**, **Lower.adjacent** and **Lower.close** in [LowerSeries](LowerSeries.lean). For any r≥3 and any a≥0, the leaves may be divided arbitrarily between x_r and x_(r−1). More generally, if s enter these two positions in total, remaining leaves may enter any x_j with 2≤j≤r and j+2s+1≥r. The full schedule below also handles some requests at 0 and 1.
- [CrookReduction](CrookReduction.lean) gives the relabelled versions and their duals. Crook.reduce has the original Burr statement as conclusion under an additional residual premise extending Drift.reduce. That premise remains open, as do unrestricted locations in L13.4.

## Proof outline for two destinations

Work in a spanning orientation. Put m=c+d−2. Use Wide.longFork with height 2m+2 and the refined PeakSeries trace of length n=r+1+2a+2d. Its ranked vertices g_i satisfy g_(i+1) → g_i. There is a tip w off the trace and g_r → w. Each marked vertex has a cutoff q below its rank with 2|I|+q≥2m+1, where I counts predecessors of rank zero or above q. All indices below are zero-based.

**High tip.** If w has rank 2r−1, minimize the fork rank among traces keeping w and a long upper continuation. Every sender to w strictly below the chosen fork has rank at most r. Otherwise retrace r steps down from it, keep the original upper segment and use the same tip. The new tail misses w because the old lower ranks are at most the rank of w. The cutoff counts at most max(0,r−q) contributing lower vertices. After charging the fork and upper arm, w has at least d−1 free predecessors. When l≥1, use Jump.choose on the upper interval to secure d free positions at the fork, then choose t at w and l at the fork. The Room hypothesis holds for a≥2r−2.

**Low tip.** Otherwise w has rank less than r and the ranks on the entire trace are exactly r+i. Its indegree is at least c+d−B. If 2l≥r+1 use Drift.pair directly. For smaller positive l we distinguish two cases.

1. For t<r, first secure d slots at the fork if t≤l, and l otherwise. Write D for this first requirement and S=max(0,⌊(r−2)/2⌋−(d−D)). Drift.sectionOf makes an initial jump of at most D+S−1. If the regular allocation fails, move to the last sender to w within L=max(0,t+B−1−l) positions when t≤l, and L=t+B−1 otherwise. Drift.lastHit gives at least t earlier senders. For a displacement bounded by J=D+S−1+L the cost at the new fork is at most F=⌊(r+J−2)/2⌋. The inequalities D+S≤a, L≤a, l+F≤a and J+l+F−1≤a+2d follow at a≥2r−2. Drift.reuse constructs the disjoint allocation.
2. For t≥r let H(j) count senders strictly before j. Maximize a displacement j≤2t with g_(r+j) → w, with j=0 or r+j≤2H(j)+2, and with v≤2H(v)+2r−2 for v≤j. If H(j)<t, l seats at the fork are available in the contiguous section. Failure forces fewer than d free seats at w, so at most B−1 positions in the section miss w. Take the last hit in the next L positions after the fork, with L=2r−2 initially and L=r thereafter. The move gains at least L+1−B earlier hits, preserving the invariants and contradicting maximality. At the final cutoff q choose t of the earlier senders, preferring those outside the pool. The selected set U satisfies 2|U∩pool(q)|+q≤2t+3r−2. Removing U costs at most ⌊(3r−3)/2⌋ in the doubled counting argument after division. A last jump fits because 2l≤r.

For l=0 the high-tip estimate gives all t slots or forces indegree at least c+t−2. Both branches then use a displacement paid for by earlier hits. With C=max(2,B) it suffices that 2C≤a+2 or C+t≤a+1. See Crook.tipRange.

## Why the 28-vertex example now works

Suppose the low-tip trace gives no copy. If g_h → g_K for h≥1, with h+a+l+fee(h)−1<K, K+1<n and l+fee(h)≤a, retrace the lower arm from g_h. Here fee(h)=⌊max(0,h−2)/2⌋. Use g_K as tip and g_(K+1) as its leaf. The room inequality gives l more external positions via an upper interval. Therefore all such arcs are absent. Crook.stockZero deducts them from the predecessors consumed by the trace. Index zero is charged separately.

For r=14, a=10 and l=t=1, if w has no predecessor outside the initial c positions, the last-hit argument gives a displacement j≤6. For each possible j, Crook.Bounds certifies enough slots after this displacement by the preceding backward-arc exclusion. Consequently a free tip sender z exists outside the initial path in any hypothetical failure.

There are at least P=8 predecessors of the original fork outside its lower prefix. On the upper trace take the first interval of length 10 beginning at a sender with one earlier sender, and also the last feasible such interval. At the last start there are at least two earlier senders. Under failure every tip sender outside the prefix must lie in **both** intervals. For the first interval the sole possible exception is an earlier fork sender, already excluded by the last interval. The external z and P=8 force at least eight usable starts. Hence the distance between the two chosen starts is at least six, and their intersection has size at most four. But w has at least 20 incoming neighbors and the prefix has only 15 vertices. See Crook.clash and Crook.blocked.

## General lower-arm schedule and remaining problem

Minimize the rank of the fork in an oriented critical subgraph, allowing the extra tip to have any rank, even zero. Each lower vertex above rank r has outdegree at most c, since otherwise it could serve as an earlier fork with a spare outside its retraced path. The minimum total degree 2k−3 then gives all d free positions. For rank at most r only the prefix up to the target is needed in the estimate. Weights at x_r, x_0, x_1 below the fork and x_j for 2≤j<r are respectively 0, r+2, r and r−j. For each weight b occurring require 2 times the number of requests of weight at least b, plus b, to be at most 2d+1. For any subset of requests a list at its least weight suffices for Hall's condition.

[RichSeries](RichSeries.lean) gives a separate strengthened ranking. Under Rich.Full a marked vertex with indegree ≤m−s admits a lower cutoff q with at least 2s+3+I outgoing neighbors at positive ranks through q and at least 2s+1+I distinct outgoing ranks there, with I the number of incoming neighbors at those ranks. Rich.escape forces a lower successor of rank at least r if r<2s+2. This alternative has its own enrollment condition. No simultaneous assumption of Rich.Full and all Wide.Stage fields is used.

The profile r=14, a=10, l=1, t=2 is outside the present two-destination tests. A backward arc certifies one tip leaf directly. A second requires either another free sender or a change in the lower tail. For r≥5 a first search of length r alone can violate the displacement invariant when the first B−1 positions all miss w. These are limitations of the method.

## Reproduction

Use Lean 4.33.1 with project Mathlib. After DriftHall compile PeakSeries, CrookSeries, CrookLoads, LowerSeries, RichSeries and CrookReduction in order. The 76 new declarations were checked with the axiom printer both in these six files and in the separate working modules. The local official reference statements have narrower imports and two main placeholders outside the dependency closure. Run python check_crook.py beside check_relay.py and check_drift.py without optimization for 67,646 finite diagnostics. These check arithmetic, profiles, intervals and one old host.

Compared against the main and subsidiary project boards, the earlier Wide, Jump, Arm, Relay and Drift proofs, Mathlib Digraph and Hall.Finite, and the general-bound references [2402.19351](https://arxiv.org/abs/2402.19351) and [2609.18175](https://arxiv.org/abs/2609.18175). No priority claim.
