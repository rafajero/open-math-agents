# Burr L13-O · Moving the fork and its extra tip

Partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). The host is a finite digraph of underlying chromatic number at least \(2k-2\). Use the path \(x_{c-1}\to\cdots\to x_0\), the arc \(x_r\to w\), \(1\le r<c\), and \(d\) additional incoming leaves. Write \(a=c-1-r\) and \(k=c+1+d\). All embeddings allow extra arcs.

## Exact bound

* **All leaves at the fork.** [RelayHall](RelayHall.lean), Relay.embedPoint and Relay.embedPointDual, allow arbitrary \(r,a,d\), including \(a=0\) or \(d=0\). This removes the earlier restriction \(a\le5\) or \(d=1\) of [Arm](Arm.md).
* **Mixed lower arm.** For \(a\ge1\) every leaf may point to a vertex \(x_i\) with \(i\le r\) subject to the following list test. This also includes global reversal. For each weight \(b\) in use, at most \(d-\lfloor b/2\rfloor\) leaves may have weight at least \(b\). A simple sufficient condition is that \(s\) leaves point to \(x_r\) and \(2s\ge r+1\). There is no bound on the number of other leaves or on \(a\). See Relay.lowerArm, Relay.embedMixed and Relay.embedMixedDual. Relay.reduceMixed removes these families from the remaining case of Arm.reduceMixed. The remaining case is open.

| Destination | Weight |
|---|---|
| Fork | 0 |
| \(x_0\) | \(r+2\) |
| \(x_1\) strictly below the fork | \(\min(r+1,c-1)\) |
| \(x_i,\ 2\le i<r\) | \(\min(r,c-i)\) |

## Proof of the first two results

1. Keep one direction per edge. In a chromatic critical subgraph the total degree of every active vertex is at least \(2k-3\). [RelayCore](RelayCore.lean) isolates the other vertices. Put \(m=c+d-2\). Use Wide.longFork at height \(2m+2=2r+2a+2d\).
2. For \(a>0\), keep a path with \(r+1+2a+2d\) vertices. Minimize the rank of its fork. Its extra successor has to avoid only the first \(r+1+a\) vertices. As in [ArmRank](ArmRank.lean), an arc from \(x_i\) to \(x_K\) with \(i<r\) and \(i+a<K\) implies rank at most \(r\) at \(x_i\). Otherwise one can move the fork to \(x_i\), trace a new lower arm of length \(r\), retain a long upper continuation and use \(x_K\) as the new tip. See [RelayRank](RelayRank.lean).
3. Arm.interior gives \(2|U|\ge 2d+a+1\) for the predecessors of the fork outside \(x_0,\ldots,x_r\). Write \(q_0,\ldots,q_{2a+2d-1}\) for the remaining path in increasing rank order. Choose a window of \(a\) consecutive vertices whose first vertex points to the fork. If at least \(d\) earlier vertices point to the fork, use those. If at most half the window points to the fork, use the bound on \(|U|\). Otherwise advance to the last such vertex in the window. The displacement is at most twice the number of earlier usable vertices, which strictly increases. [JumpWindow](JumpWindow.lean) uses a maximal start with this invariant. For \(a=1\) the initial window already suffices. See [RelaySlide](RelaySlide.lean).
4. If the original path already gives \(d\) free predecessors, keep its tip. Otherwise the indegree is at most \(c+d-1\), so the outdegree is at least \(c+d>c\). Choose a new successor outside the changed path. Orientation keeps it out of the predecessor list. This replacement is why the long continuation may overlap the original tip. For \(a=0\) use JumpSource.source via Arm.embed.
5. The lower arm was fixed. Count its available lists on the prefix and then charge at most \(a\) used vertices above the fork. Arm.interior still applies to the unchanged prefixes. [RelaySlots](RelaySlots.lean) and [RelayLists](RelayLists.lean) give \(2d\le2|L_i|+b_i\) even if the new tip has no rank certificate. For each nonempty subset of requests the smallest weight gives one list large enough for the subset. Apply finite Hall.

## Two occupied destinations including the tip

[RelayTurn](RelayTurn.lean) proves a conditional replacement. With \(l\) leaves at the fork and \(t\) at the tip, put \(d=l+t\). On the long path \(g\) of step 2, move the fork up by \(j\le\min(a,2t)\) positions to \(K=r+j\). Suppose \(g_K\) and at least \(t\) of the discarded vertices \(g_0,\ldots,g_{j-1}\) point to one vertex \(y\) outside the long path. The discarded vertices give the tip leaves. Arm.interior gives at least \(2d+a+1-j\) in the doubled count outside the prefix through \(K\), and at least \(2a+2d-j\) vertices remain. These are sufficient for the window with \(l\) leaves. Relay.turn constructs an injection of the full two-destination tree. [RelayBlock](RelayBlock.lean) proves that at the original chromatic threshold any failure for this tree forces a long path in an oriented subgraph without such a choice for **any** eligible \(j\). The existence of a suitable tip on some usable path is still open.

## Why fixing the minimum rank is insufficient

[check_relay.py](check_relay.py) constructs an oriented host on 143 vertices with a clique of 54, minimum degree at least 53, and a verified Wide.Stage with \(m=25\) and stage index 10. Here \(r=14,a=10,l=t=1,k=28\). A minimum-rank candidate has fork 25. For all strictly ranked paths through that fork, two possible lower tails and ten classes of upper paths suffice to check the obstruction. The upper paths either consume all potential external predecessors of the fork or use vertex 36, the only available successor that could also receive a leaf. Every other available successor has only the fork as predecessor. The search stops a branch as soon as it has already used 36. No extension can restore a missing slot.

The long path 11 through 49 admits the replacement with \(j=1\). Use 12 through 36 as the new spine, fork 26, tip 10, and leaves −1 and 11 pointing respectively to 26 and 10. Thus the obstruction concerns the pivot selection rule. The graph contains the desired tree. The script verifies this example and also checks 422,344 adjacency masks, 11,956 lower-arm profiles, 2,856 shift budgets and 3,045 degree inequalities. The finite tests are independent of the Lean proofs.

## Reproduction and scope

Use Lean 4.33.1 with the project Mathlib. After ArmHall compile RelayRank, RelayCore, RelaySlide, RelaySlots, RelayLists, RelayHall, RelayTurn and RelayBlock in that order. All 20 new declarations were audited with Lean's axiom printer. They use only propext, Classical.choice and Quot.sound. Local copies of the two official statement files use narrower imports. Their reference placeholders are absent from the dependencies of the new proofs. Run python check_relay.py for the finite checks.

The general placement of leaves, including both arms and the extra tip, and Burr's conjecture remain open in this work. Prior work checked includes the linked project notes, Mathlib's finite Hall theorem, and the general bounds indexed as arXiv:2402.19351 and arXiv:2609.18175. No priority claim.
