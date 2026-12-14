# Burr L13-R · A complete result at distance two and a shorter upper arm

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). The directed path has arcs x(i+1) → x(i) for 0 ≤ i < c−1. Add x(r) → w with 1 ≤ r < c, and d distinct extra leaves, each sending one arc to a base vertex. Put a = c−1−r and k = c+1+d. In every finite digraph of underlying chromatic number at least 2k−2, the following families embed, as do their global reversals. The copy need not be induced.

* **Every distribution for r = 2**, for all a,d ≥ 0, including all d leaves entering w. See Bridge.Second and Bridge.second in [BridgeReduction.lean](BridgeReduction.lean). Together with ForkBound, this settles both distances 1 and 2.
* **Two attachment vertices** x(r) and w with arbitrary counts l,t and l+t=d. For r ≥ 3, it suffices that a ≥ ⌈3r/2⌉−2. The previous uniform condition in [Crook](Crook.md) required a ≥ 2r−2. See Bridge.uniform. The case t=0 already works at every length by Relay.
* **Shorter lengths under separate conditions.** For r ≥ 2 and l ≥ 1 see Bridge.pair and the explicit arithmetic criterion Bridge.Bounds in [BridgeSwitch.lean](BridgeSwitch.lean). In particular, Bridge.witness29 proves the previous test case r=14, a=10, l=1, t=2 at chromatic threshold 56. This is a theorem for every eligible host. Here c=25, k=29. The uniform sufficient length for r=14 drops from 26 to 19. The length 10 uses the special criterion.

Bridge.embed and Bridge.embedDual handle the alternatives via relabeling. Bridge.reduce extends Crook.reduce with an **open residual hypothesis**. Its conclusion has the type of the original Burr statement. Neither the unrestricted fork problem nor Burr in full is proved here.

## Distance two

When a leaf enters the ordinary path, Third.embed already applies. Otherwise let every leaf enter w. Reverse the host, extract an oriented critical core by Relay.critical, then reverse back. Thus the degree bound 2k−3 holds at each receiver, including w. Third.splitPair supplies a base with at least d unused predecessors at every ordinary path vertex. If w has d outside the path, finish directly.

Otherwise indeg(w) ≤ c+d−1, so outdeg(w) ≥ c+d. Reserve d external predecessors of x(1). Avoid those d vertices and x(1),…,x(c−1), a total of c+d−1. There is a free exit w → z, with z allowed to equal the discarded x(0). Use the new tail x(2) → w → z. The new tip is the old x(1) with all d reserved leaves. Bridge.turn verifies injectivity, arc preservation and availability. This argument does not require a lower bound on a.

## Two destinations

Use the ranked path of Wide and the split in Crook.highSplit. Write m=c+l+t−2. For the difficult low tip, the long path has exact ranks f(g(i))=r+i. The following are two alternative ways to complete it.

1. **Return arcs and two simultaneous choices.** If g(h) → g(K) is an early enough return, take the least positive such h, move the fork to g(h) and make g(K) the tip. Follow the old path through g(0) and continue down the ranks to complete the lower arm. The minimality of h keeps lower senders into g(K) at rank ≤ r. Bridge.highStock combines this with the rank cutoff at g(K) to leave t senders. Bridge.back controls how much of the upper arm may be skipped and protects the fork's reserve. If no such move succeeds, Bridge.stockZero bounds the number of occupied predecessors at chosen indices. Bridge.shifted then forces at least t free senders into the original tip.
2. In [BridgeWindows.lean](BridgeWindows.lean) let X,Y be the predecessor sets of the fork and tip after excluding the fixed prefix. A start b with q(b) in X uses the consecutive upper segment W(b) of a vertices starting at q(b). We need disjoint sets of sizes l,t in X and Y outside the segment. If every start fails, the initial segment uses many members of X. At the last possible start B, enough of X has become available, forcing fewer than t members of Y outside W(B). Earlier starts with l members of X outside both segments force an upper bound of 2t−2 plus the size of their overlap on |Y|. Bridge.windows derives the contradiction under the displayed hypotheses in the Lean file. Bridge.Bounds combines these inequalities with the return-arc test. For the 29-vertex case the proof takes lo=4, P=9, Q=6, then (lo,p)=(4,2+j) for j≤5 and (6,1+j) for 6≤j≤7.
3. **Moving with many tip requests.** In [BridgeMove.lean](BridgeMove.lean) let H(j) count senders to w at indices strictly below j. A shift j costs at most 2H(j) and at most 2t. While H(j)<t keep r+j ≤ 2t+2. Maintain v ≤ 2H(v)+r for every v ≤ j. With b=⌈r/2⌉, seek the last hit in a segment of length t−H(j)+b−1 if t−H(j) ≤ 2b−2 and of length 2b−2 otherwise. Bridge.push obtains a shift with H(j) ≥ t. Choose the t senders after seeing the fork's cutoff q. Bridge.pick gives 2|U ∩ pool(q)|+q ≤ 2t+2r. Bridge.plenty completes the embedding when r ≤ 2t+2 and the arm and load conditions hold.
4. Bridge.uniform splits off empty destinations and large fork loads. For 2l < r, use Bridge.plenty if r ≤ 2t+2, and Bridge.few with Bridge.pair otherwise. The common sufficient length is ⌈3r/2⌉−2.

## A limit and a next question

Blindly extending the distance-two swap needs a second exit when r=3. In check_bridge.py take the path 3 → 2 → 1 → 0, add 3 → 4 and eight successors of 4, all sinks. A transitive tournament of order ten sends to the four path vertices and all eight sinks. The host has minimum total degree at least 9 and chromatic number at least 10. The path vertices have spare predecessors, but 4 cannot start a two-edge path. The tournament alone contains the target. This only rules out that local move under those assumptions. It does not impose the full criticality or ranking conditions. A next step is to select the tip and the two-edge continuation together, exploiting the ranks before fixing the lower path.

## Reproduction and scope of the checks

Use Lean 4.33.1 with the project Mathlib. After CrookReduction compile BridgeWindows, BridgeSwitch, BridgeMove and BridgeReduction in order. All 33 new theorems were compiled both in the 15 working modules and in these four files. All 33 axiom reports list only propext, Classical.choice and Quot.sound. The local reference statements have narrowed imports and two main placeholders outside the dependency closure.

Run python3 check_bridge.py without optimization for 83,080 finite diagnostics. The interval tests enumerate two sets on eight indices for four parameter choices and check each eligible pair. The other tests check numeric conditions, the swap budget and the specific examples. These are separate from the Lean proofs.

Compared with the main and subsidiary project boards, Third, Wide, Jump, Relay, Drift, Crook, Lower and Rich, Mathlib Digraph and Hall.Finite, and the general bound in [2402.19351](https://arxiv.org/abs/2402.19351). No claim of priority.
