"""Check two partition enumerations, eight individual witnesses and the retraction."""
from collections import Counter
from pathlib import Path
import json

def myc(G):
    n=len(G)
    return ([s|{x+n for x in s} for s in G]+[s|{2*n} for s in G]+[set(range(n,2*n))])
def layer(G,C):
    for _ in range(3):
        n=len(G)
        G=myc(G)
        C=C|{n+v for v in C}
    return G,C
F,I=layer([set(range(3))-{v} for v in range(3)],{0})
L=sorted(I)
D=sorted(set(range(len(F)))-I)
assert L==[0,3,7,10,15,18,22,25] and len(D)==23
assert all(not (F[v]&I) for v in I)
def parse(path):
    samples={}
    bins={}
    for row in Path(path).read_text().splitlines():
        tag,b,t,d=row.split()
        b,t=int(b),int(t)
        if tag=='b':
            assert 0<b<256 and 2<=t<=5 and (t==5)==bool(b&1)
            assert (b,t) not in bins
            bins[b,t]=int(d)
        else:
            assert tag=='w' and L[b]==t and len(d)==23
            g=dict(zip(D,map(int,d)))
            assert set(g.values())==set(range(5))
            assert all(g[x]!=g[y] for x in D for y in F[x]-I)
            assert [v for v in L if len({g[x] for x in F[v]})==5]==[t]
            samples[t]=g
    assert set(samples)==I
    return samples,bins

def expand(samples):
    # P64 example. The hub numbered 0 is restored. Cycle index 87 is the anchor.
    N=89
    W=[set(range(91))-{i} for i in range(2)]+[{0,1,2+(t+1)%N,2+(t-1)%N} for t in range(N)]
    J={0,2+88}|{2+t for t in range(1,88,2)}
    P={x:0 if x==89 else 1 if x==0 else 2 for x in J}
    Q={0,1,2+86}
    for k in range(3):
        n=len(W)
        d=2**k*4-1
        P.update({n+x:P[x]+d for x in J})
        P[2*n]=2*d
        J=set(P)
        W=myc(W)
    assert len(W)==735 and len(J)==375
    X={x for x in J if P[x] in I}
    assert len(X)==8 and {P[x] for x in X}==I
    assert X<=set.intersection(*(W[v] for v in Q))
    assert all(P[y] in F[P[x]] for x in J for y in J&W[x])
    assert all({P[y] for y in J&W[x]}==F[P[x]] for x in X)
    # A concrete induced copy of the 31-vertex core.
    A=[89,0,90]
    for n in (91,183,367):A=A+[n+x for x in A]+[2*n]
    assert all(P[x]==i and {P[y] for y in W[x]&set(A)}==F[i] for i,x in enumerate(A))
    assert {1,2,3}.isdisjoint(A)
    assert all({1,2,3}-{x}<=W[x] for x in [1,2,3])
    for v,g in samples.items():
        h={x:g[P[x]] for x in J-X}
        for x in X-{A[v]}:
            h[x]=min(set(range(5))-{h[y] for y in W[x]&J})
        assert set(h)==J-{A[v]}
        assert all(h[x]!=h[y] for x in h for y in W[x]&h.keys())
    # Extra independent copies of three non-original hub descendants.
    # Each added vertex has exactly the old neighbourhood of its prototype.
    clones={}
    for t in (91,183,367):
        assert t in J and P[t] in F[0] and t not in X
        for _ in range(4):
            w=len(W)
            clones[w]=t
            W.append(W[t].copy())
            for v in W[t]:W[v].add(w)
            J.add(w)
            P[w]=P[t]
    assert len(W)==747 and len(J)==387
    assert all(W[x]==W[t] for x,t in clones.items())
    assert all(P[y] in F[P[x]] for x in J for y in J & W[x])
    for w in range(2,90,2):
        g=[None,None]+[None if t==w else ((t-w)%89-1)%2 for t in range(2,91)]
        for k in (2,3,4):g.extend([k]*len(g)+[0])
        g.extend([g[t] for t in clones.values()])
        assert len(g)==747
        assert all(g[y]!=g[x] for x in range(len(W)) if g[x]!=None for y in W[x])
    from itertools import combinations
    R={1,88}
    anchor=89
    chosen=sorted(X-{anchor,730})
    assert len(chosen)==6
    group=set(chosen)|{anchor}
    assert not any(W[x]&group for x in group)
    rows=[]
    for h in chosen:
        T=R|{h}
        assert all(T-{v}<=W[v] for v in T)
        common=set.intersection(*(W[v] for v in T))
        assert len(common)>=5 and common<=W[anchor] and common<=J-group
        private=0
        for K in combinations(sorted(common),5):
            assert all(not W[v]&set(K) for v in K)
            if set.intersection(*(W[v] for v in K)) & group == {h}: private+=1
        assert private==0
        rows.append([h,len(common),private])
    for v,g in samples.items():
        h={x:g[P[x]] for x in J-X}
        for x in X-{A[v]}:h[x]=min(set(range(5))-{h[y] for y in W[x]&J})
        assert set(h)==J-{A[v]} and all(h[x]!=h[y] for x in h for y in W[x]&h.keys())
    return sorted(X),rows
samples,B=parse('dist.txt')
samples2,B2=parse('dist2.txt')
assert B==B2
X,rows=expand(samples)
assert expand(samples2)==(X,rows)
solo=Counter()
for (mask,k),w in B.items():
    if mask>1 and mask.bit_count()==1:solo[k]+=w
p=sum(solo.values())
e=sum((5-k)*w for k,w in solo.items())
a=sum(w for (mask,k),w in B.items() if mask&1)
assert (sum(B.values()),a,p,e)==(23713820,21506358,1121997,1137664)
assert e<=3*p and solo[2]>0
print(json.dumps(dict(graph_order=31,domain=23,all_partitions=sum(B.values()),blocked_anchor=a,
    single_other_without_anchor=p,neighbour_colours_of_anchor=dict(sorted(solo.items())),
    single_other_after_reinsertion=e,individual_critical_points=L,extension_order=375,
    extended_critical_points=X,partitions_other=sum(B.values())-a-p,
    nonempty_bins=len(B),augmented_order=747,augmented_restoration=387,rows_h_common_private=rows),indent=2))
