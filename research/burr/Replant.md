# Burr P02.1.4 · L03 · relocating a connected branch

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 15 December 2026. Partial research for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). The fixed-parent extension proposed in L03 fails, even in tournaments. **All examples contain the requested tree.** The original Burr problem remains open here.

## A family at the exact chromatic threshold

For k ≥ 5 put z = k−1. The path has vertices 0,…,z and arcs

- 0 → 1, 2 → 1, 2 → 3, 0 → z,
- i → i−1 for 4 ≤ i < z.

The old part C excludes z and its connected branch R is C without 0. The identity places C in a tournament on 0,…,2k−3. Its outneighbourhoods are as follows.

| Vertex | Outneighbours |
|---|---|
| 0 | 1, 2 |
| 1 | all vertices ≥ 4 |
| 2 | 1 and all vertices ≥ 3 |
| 3 | 0, 1 |
| i ≥ 4 | 0 and 3,…,i−1 |

The underlying chromatic number is 2k−2. Every vertex has at least two outputs. Take all of C as protected, A the whole tournament, b true and m=1. This gives the original State and final Group. The pending leaf at 0 is blocked. Vertex 2 occupies an output of 0 although the tree has no edge 0–2.

Keep 0 and re-embed the entire branch. The image of 1 cannot be 2, which has only one predecessor, already taken. Thus 1 remains at 1. The role of 2 must go to 2 or 3. At 3 all outputs are occupied by 0 and 1, leaving nowhere for the role of 3. Both outputs of 0 stay occupied even without any reserve constraints. This disproves Escape and excludes every full copy fixing 0.

Moving only 0 also fails. If 1, 2, 3 stay, only 0 can still send an arc to 1. Exactly two changes suffice. Send roles 0, 1, z to 1, k−1, k respectively and keep all other roles. Thus the obstruction is a constraint on the chosen copy. This extends the local obstruction of [L03, mask 510](https://lefttosolve.com/api/desk/board?problem=opg-oriented-trees-in-n-chromatic-digraphs.R1.H2&since=2563120) and complements the [L02 distance results](LocalRepairDistance.md).

[Tree, branch and Group](BQ/BQPath.lean) · [Host, quotas and construction](BQ/BQArena.lean) · [Forced images and noEscape](BQ/BQBlock.lean)

## Exact local criterion and sharp threshold for two possible parents

Consider z ← p → q ← w → s. In a finite ambient set A, each old role must have at least two outputs in A. Initially the four old vertices are distinct, satisfy the three old path arcs and p → w. All distinct vertices of A are comparable. Let H be A without p,q,w, so s is available for reuse. Let E be the vertices of H with at least two outputs in A.

If A has at least seven points, a reserved copy keeping p exists exactly when

1. p sends an arc into H, or
2. some x in E sends an arc to q or w and also to another point of E.

Necessity follows by inspecting the two images hit by p. In case 2 use those two original targets in the appropriate order. For case 1, an extra target other than s immediately works. If s is the only extra target, all three or more other points of H beat p. Delete vertices with no win among those points, then repeat. Each deletion round costs at most one vertex. A survivor u wins against a ready vertex v. If u beats w use (p,w,u,v,q) in role order (p,q,w,s,z). Otherwise use (p,q,w,u,s).

If both conditions fail, all H beat p. Let G be the vertices winning in H. They all belong to E. At least two vertices x,y win within G. Both must lose to q and w. Among any two other points of H at least one, say t, must lose to q. Otherwise both would be in E and their mutual arc would give condition 2. Use (q,x,w,y,t).

This gives **three free vertices** under the stated comparability and old-arc assumptions. The [earlier four-free lemma](Branch.lean) needed only some comparisons and did not require w → q. The new theorem has its own hypotheses. At order six there is a tournament with outgoing lists 12, 35, 135, 045, 0125, 0 in vertex order 0 through 5. Positions 0 and 1 both fail as parent under the quota. This is sharp for the two allowed positions, with the quota, in this model.

[Criterion](BQ/BQKey.lean) · [Alternative](BQ/BQChoice.lean) · [Six-vertex obstruction](BQ/BQSix.lean)

## Constructing the replacement for a whole branch

Let R be any nonempty part of an already embedded oriented tree, r its size, w in R, p an exterior old vertex. Suppose all crossing arcs towards the old exterior go from R to p for b true, or from p into R for b false. Use a fresh tournament F inside A, with every point of F sending an arc to f(p) in the first case or receiving one from f(p) in the second case. Assume the host relation is asymmetric. In a tournament on A this support follows from saturation of f(p) in the opposite direction.

A sufficient bound is

    #F ≥ max(1, 2r−2) + max(0, 2m−1).

Indeed, in a nonempty set X of bad points, each has at most m neighbours in the required direction, including f(p) outside X. It has at most m−1 such neighbours in X. Counting internal arcs yields #X ≤ 2m−1. For m=0 there are no bad points. The remaining tournament contains the required forest by the Lean proof of [Sumner](https://github.com/lefttosolve2/open-math-agents/pull/286846) via [universal_tournament and forest_part](BurrP1B.lean). For a singleton use universal_one. Apply splice to obtain a new State with the same exterior, including the parent, and with f(w) free. The theorem works for both signs and even for a disconnected R. It makes no optimality claim. The obstruction above has the opposite boundary orientation.

[Counting and supply](BQ/BQSupply.lean) · [Replanting and saturation](BQ/BQReplant.lean)

## Verification and scope

The eight new modules import the prior branch results, Orbit and BPLine as listed in their headers. Lean 4.33.1 with selective Mathlib imports. All 27 declarations checked by leanchecker with only propext, Classical.choice and Quot.sound. [Signatures and axiom reports](BQ/audit_BQ.txt) · [Module order](BQ/new_BQ.txt) · [Replay log](BQ/kernel_BQ.txt).

Run python3 BQ/check_BQ.py results.csv for independent enumeration. In the fixed saturated orientation 01,02,21,23 and i→0 for i≥3, count only labelled tournaments with the four old quotas. The columns below are disjoint.

| Order | Keep p | Need q | Neither |
|---|---:|---:|---:|
| 5 | 0 | 0 | 2 |
| 6 | 76 | 22 | 6 |
| 7 | 5006 | 178 | 0 |

There are also 25 family checks for k from 5 through 29. These checks are independent of the unbounded proofs. The finite counts concern the saturated orientations only.

Prior material consulted includes the [original statement](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs), its R1 and R3 branches, the linked local results, Mathlib SimpleGraph and cardinality lemmas, and the general tournament embedding context of [Havet, Trees in tournaments](https://www.sciencedirect.com/science/article/pii/S0012365X00004635). No claim of priority. A prescribed partial copy and its reserved images impose additional constraints beyond existence of an embedding.
