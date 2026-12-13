"""# Burr P02.1 · A leaf schedule for hosts of large girth

Rafael Jerônimo de Lima e Silva (@rafajero) and Codex, 13 December 2026

**Partial result, written proof.** Let T be any oriented tree of order k ≥ 2. A finite digraph D contains T if its underlying simple graph has chromatic number at least 2k−2 and has no cycle of length at most the undirected diameter of T. In particular girth at least k suffices. Forests have infinite girth. The conclusion only asks to preserve the arcs of T.

This is a sufficient condition on the host. It leaves the unrestricted Burr conjecture open. The proof below is independent of Burr for smaller orders. It makes no claim of priority.

## 1. Growing a group of leaves

Delete loops and resolve every digon arbitrarily. This preserves the shadow. For any connected part U of T, call c a cost if every induced part of the host with chromatic number at least c contains U. A single vertex costs 1.

Let B be connected and add a nonempty group of leaves to B to obtain U. All new arcs point from their parents to the leaves, or all point from leaves to parents. There may be many parents. Write d for the largest degree of any affected parent **in the chosen direction in U**, including the old arcs in that direction. If B costs c, then U costs at most c + 2d−1.

Indeed in a host part A remove the vertices having fewer than d neighbours in the chosen direction in A. They induce a (2d−1)-colourable graph. Every subset of them spans at most (d−1) times its size in edges by counting the chosen direction. Hence every nonempty subset has a vertex of degree at most 2d−2 and greedy deletion works. By subadditivity what remains has chromatic number at least c. Embed B there. Restore the removed host vertices to the pool for choosing leaves.

Attach the leaves one at a time. If z is pending with parent p, every already used neighbour of the image of p comes from a tree neighbour of p. Otherwise the extra edge closes a cycle of length dist(p,w)+1 for some already placed vertex w. The path from p to w is already in the copy because it is connected. Its length plus one equals dist(z,w), at most the diameter of T. The orientation of an existing edge cannot be reversed because the host was oriented. Thus at most d−1 neighbours in the required direction are occupied and the next leaf fits. This argument deals with competition between different parents without assigning disjoint pools.

## 2. A schedule costing at most 2k−2

Work by induction on the size n ≥ 2 of the current tree. Always retain a connected tree. Reversing a removal means applying the preceding rule. If the tree is a star, start at its centre and add its leaves in at most two groups by direction. The cost is 1 + 2(n−1) minus the number of nonempty groups, at most 2n−2. This includes a single edge.

Otherwise the non-leaves induce a tree H of order at least two. Each end p of H has a unique inner neighbour t and at least one leaf. There are three possibilities.

1. Some end has a leaf whose direction at p differs from that of pt. Remove all r ≥ 1 such leaves at p. The degree charged on restoration is r. This spends 2r−1 and saves one colour relative to the allowance 2r.
2. In the remaining cases every end is a pure source or sink in the current tree. If two ends have the same sign, remove their respective sets of r,s ≥ 1 leaves together. The charge on restoration is 2 max(r,s)+1 ≤ 2(r+s)−1.
3. Otherwise H has exactly two ends, a source x and a sink y. Hence H is a path.
   * If H has just two vertices, use the opposite double star with x → y, r leaves out of x and s leaves into y. It costs 2(r+s)+2 by BurrExchange.choosePair and realize (mode true). For a direct proof, if no arc has tail outdegree ≥ r+1 and head indegree ≥ s+1, charge each arc to a deficient endpoint. Each vertex pays at most r+s, giving a (2(r+s)+1)-colouring by the preceding deletion argument. On a suitable arc the two leaf pools are disjoint by absence of triangles, since the diameter is three.
   * Otherwise let q be the inner neighbour of x. Remove the r leaves of x. This costs 2r+1 on restoration. Now x is an incoming leaf of q and q has one remaining inner neighbour t. If q → t, remove all incoming leaves at q, saving one colour as in case 1. If t → q, remove all incoming leaves at q and at y together, saving at least one colour as in case 2. This second removal is valid even if q has outgoing leaves, since these do not count in its indegree. In either case the second saving cancels the first excess. The two distinct vertices q and y are retained. Apply induction only after these two removals.

All inductions terminate. Reversing the schedule gives the bound. In the two-step case intermediate costs may exceed twice the intermediate order minus two. Only the combined charge is used.

## 3. Formal status and checks

* MovingBridge.lean proves a separate conditional bridge argument. Nested viable root sets let the two pieces move in the whole host. With at most one possible immediate fold, smaller Burr gives compatible pieces under the original threshold. A short cycle would be needed for a more distant collision.
* Batch.lean proves the group extension, the cost of a plan and the implication from a plan within budget to containment. Its hypothesis is acyclicity of every induced set of fewer than k vertices. It uses the existing opposite double-star proof from BurrExchange.lean. Neither universal existence of the plans in section 2 nor the sharper diameter condition is claimed as Lean-verified here.
* Run python verify_batch.py 10 to generate and independently check 32,234 schedules through order ten, up to oriented isomorphism. This is a check of tree schedules only. The counts for orders 2 through 10 are 1, 3, 8, 27, 91, 350, 1376, 5743 and 24635.
* Sources in this directory use Lean 4.33.1, with dependencies as described in BurrP1B.lean. Local statement imports are reduced. The audited declarations use only propext, Classical.choice and Quot.sound. This is not an official solution submission.

The outstanding problem is to handle extra neighbours coming from chords of an embedded connected part. The schedule has explicit slack in cases 1 and 2. It can be used to account for some of those neighbours if the losses can be shared across parents.

Finite check of Burr leaf plans, no external packages, Python 3.10+.
Usage: python verify_batch.py 10 > plans.jsonl. Codes for rooted oriented
trees are sorted signed lists of their child codes. Minimising over roots
canonicalises the unrooted tree. Every tree occurs by attaching a leaf to
some representative of the preceding order. Reversal is not quotiented.
This verifies combinatorial certificates, not an enumeration of hosts."""
import json,sys
from collections import Counter

def adj(n,E):
    A=[{} for _ in range(n)]
    for x,y in E:A[x][y]=1;A[y][x]=0
    return A

def key(A):
    def root(v,u):
        return '('+''.join(sorted(str(s)+root(w,v) for w,s in A[v].items() if w!=u))+')'
    return min(root(v,-1) for v in range(len(A)))

def next_trees(n,old):
    out={}
    for e in old:
        for v in range(n-1):
            for a in [(v,n-1),(n-1,v)]:
                tree=e+(a,)
                out.setdefault(key(adj(n,tree)),tree)
    return out.values()

def plan(A,U):
    N={v:set(A[v])&U for v in U}
    H={v for v in U if len(N[v])>=2}
    if len(H)<=1:
        p=min(H or U)
        return ['one',p],[(s,sorted(w for w in N[p] if A[p][w]==s)) for s in [0,1]
                           if any(A[p][w]==s for w in N[p])]
    ends=sorted(v for v in H if len(N[v]&H)==1)
    assert len(ends)>=2
    def step(groups):
        base,seq=plan(A,U-set().union(*(L for _,L in groups)))
        return base,seq+[(s,sorted(L)) for s,L in groups[::-1]]
    pure={0:[],1:[]}
    for p in ends:
        t,=N[p]&H
        s=A[p][t]
        F={w for w in N[p]-H if A[p][w]!=s}
        if F:return step([(1-s,F)])
        pure[s].append(p)
    for s,P in pure.items():
        if len(P)>1:
            return step([(s,(N[P[0]]|N[P[1]])-H)])
    x,=pure[1];y,=pure[0]
    if len(H)==2:return ['pair',x,y],[]
    q,=N[x]&H
    assert len(N[q]&H)==2
    J=H-{x}
    incoming={v for v in N[q]-J if A[q][v]==0}
    assert x in incoming
    t,=N[q]&J
    if A[q][t]==0:incoming |= N[y]-H
    return step([(1,N[x]-H),(0,incoming)])

def check(A,base,steps):
    # Independently grow the proposed pieces, recomputing all fees.
    n=len(A)
    start=set(range(n))-set().union(*(set(L) for _,L in steps))
    if base[0]=='one':
        assert start=={base[1]}
        cost=1
    else:
        _,x,y=base
        assert {x,y}<=start and A[x][y]==1
        X,Y=set(A[x])&start-{y},set(A[y])&start-{x}
        assert X and Y and X.isdisjoint(Y) and X|Y|{x,y}==start
        for z in X:assert set(A[z])&start=={x} and A[x][z]==1
        for z in Y:assert set(A[z])&start=={y} and A[y][z]==0
        cost=2*len(start)-2
    for s,L in steps:
        assert L and start.isdisjoint(L) and len(L)==len(set(L))
        U=start|set(L)
        d=0
        for z in L:
            p,=set(A[z])&U
            assert p in start and A[p][z]==s
            d=max(d,sum(A[p][w]==s for w in set(A[p])&U))
        cost+=2*d-1
        start=U
    assert start==set(range(n)) and cost<=2*n-2
    return cost

if __name__=='__main__':
    old=[()]
    for n in range(2,int(sys.argv[1])+1):
        old=next_trees(n,old)
        count=Counter()
        for E in old:
            A=adj(n,E)
            base,steps=plan(A,set(range(n)))
            cost=check(A,base,steps)
            count['trees']+=1
            count['tight']+=cost==2*n-2
            count['pairs']+=base[0]=='pair'
            print(json.dumps([n,E,base,steps,cost],separators=(',',':')))
        print(n,dict(count),file=sys.stderr,flush=True)
