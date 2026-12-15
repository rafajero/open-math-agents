"""Finite checks for Owners.md, @rafajero with Codex. Python 3, standard library."""
from collections import Counter
from fractions import Fraction
from itertools import permutations
import argparse
import json


def edge(G,x,y):
    assert x!=y and y not in G[x]
    G[x].add(y)
    G[y].add(x)


def host(r,t,j):
    h=4*r
    G=[set() for _ in range(2*h)]
    H=set(range(h))
    L=set(range(h,2*h))
    for x in H:
        for d in range(1,t//2+1):
            edge(G,x,(x+d)%h)
        if t%2 and x<h//2:
            edge(G,x,x+h//2)
        for parity,budget in enumerate([r//2+j,r//2-j]):
            for i in range(budget):
                edge(G,x,h+(x-((x-parity)%2)-2*i)%h)
    assert all(len(G[x])==r+t and len(G[x]&L)==r for x in H)
    assert all(len(G[y])==r+(2*j if y%2==0 else -2*j)<t+r for y in L)
    # Both index and index-1 are present, so a nonempty proper row subset
    # always has more neighbors than its size, by cyclic connectedness.
    assert all(h+x in G[x] and h+(x-1)%h in G[x] for x in H)
    return G,H,L


def certify(T,A,G,H,f):
    W=len(T)
    assert len(f)==W and len(set(f.values()))==W
    assert {i for i in range(len(G)) if len(G[i])>=W-1}==H
    assert 2*len(H)>=len(G)
    edges=[(x,y) for x in range(W) for y in sorted(T[x]) if x<y]
    assert len(edges)==W-1
    assert all((x in A)!=(y in A) and f[y] in G[f[x]] for x,y in edges)
    reach=[0]
    seen=set(reach)
    for x in reach:
        for y in T[x]-seen:
            seen.add(y)
            reach.append(y)
    assert len(seen)==W
    a=len(A)
    b=W-a
    m=sum(len(z)>1 for z in T)
    assert a<=b and m>b+2 and 2*m>W+5
    return dict(n=len(G),k=W-1,a=a,b=b,m=m,
                T=edges,f=[f[i] for i in range(W)])


def i24(r,j):
    t=r
    G,H,L=host(r,t,j)
    h=len(H)
    m={y:y-h for y in L}
    T=[set() for _ in range(2*r+1)]
    for i in range(2*r-2):
        edge(T,i,i+1)
    edge(T,2,2*r-1)
    edge(T,5,2*r)
    A=set(range(1,2*r,2))
    C={i for i in range(2*r+1) if i not in A and len(T[i])>1}
    S=set(range(2,2*r-4,2))
    U=set().union(*(T[v] for v in S))
    assert len(C)==r-2 and len(S)==r-3 and len(U)==r-1
    x=0
    assert sum(Fraction(1,len(G[y])) for y in G[x]&L)<=1
    cols=sorted(G[x]&L,key=lambda y:(len(G[y]),y))
    assert all(len(G[y])>=i+1 for i,y in enumerate(cols))
    y=cols[-1]
    f={1:x,2:y}
    pool=G[y]-{x}
    f[3]=m[y] if m[y]!=x else min(pool)
    f[2*r-1]=min(pool-{f[3]})
    assert m[y] in f.values()
    for i in sorted(S-{2}):
        used=set(f.values())
        y=min(y for y in G[f[i-1]]&L if m[y] not in used)
        assert y not in used and m[y] in G[y]
        f[i]=y
        f[i+1]=m[y]
    assert set(f)==U|S
    assert all(m[f[i]] in f.values() for i in S)
    for i in (2*r-4,2*r-3):
        f[i]=min((G[f[i-1]]&H)-set(f.values()))
    for i in sorted(set(range(len(T)))-set(f)):
        assert len(T[i])==1
        f[i]=min(G[f[next(iter(T[i]))]]-set(f.values()))
    if j:
        good={y for y in L if len(G[y])>=r-1}
        assert all(len(G[v]&good)<r-3 for v in H)
    assert 3*(r+2*j)<=4*(r-3)
    return dict(kind='I24',r=r,j=j,p=len(U),s=len(S),**certify(T,A,G,H,f))


def chain(g,e,j):
    """Several branch vertices. One exceptional connecting column if e=1."""
    assert g>=3 and e in (0,1)
    r=4*g+8
    t=r-1
    G,H,L=host(r,t,j)
    h=len(H)
    T=[set() for _ in range(g+e)]
    A=set()
    def add_row(*neighbors):
        v=len(T)
        T.append(set())
        A.add(v)
        for w in neighbors:
            edge(T,v,w)
        return v
    def add_col(x):
        v=len(T)
        T.append(set())
        edge(T,v,x)
        return v
    for i in range(g-1):
        if i==0 and e:
            add_row(i,g)
            add_row(g,i+1)
        else:
            add_row(i,i+1)
    special={}
    ends=[]
    for i in range(g):
        while len(T[i])<3:
            leaf=add_row(i)
            ends.append(leaf)
            special[i]=leaf
    C0=set(range(g+e))
    U0=A.copy()
    p0=len(U0)
    sources=sorted(U0-set(special.values()))
    assert p0==2*g+1+e
    assert sum(not any(len(T[x])==1 for x in T[y]) for y in C0)==e
    assert not set.intersection(*(T[y] for y in range(g)))
    assert p0+e<=r and max(0,e-1)==0
    # Direct antidirected copy using distinct labels for sinks and sources.
    labels={v:i for i,v in enumerate(sorted(C0)+sources)}
    assert len(set(labels.values()))==p0+e
    assert all(h+labels[y] in G[labels[x]] for x in sources for y in T[x])
    m={y:y-h for y in L}
    f={v:labels[v] for v in sources}
    f.update({v:h+labels[v] for v in C0})
    f.update({leaf:m[f[y]] for y,leaf in special.items()})
    assert len(f)==len(T)==len(set(f.values()))
    assert sum(m[f[y]] not in f.values() for y in C0)==e
    augments=0
    if e:
        # Force one prescribed edge by shifting the entire matching.
        m={y:(y-h+2)%h for y in L}
        assert len(set(m.values()))==h and all(m[y] in G[y] for y in L)
        assert m[f[g]] in {f[x] for x in T[g]}
        fixed={f[x] for x in sources}
        assigned={m[f[y]]:y for y in special if m[f[y]] not in fixed}
        covered=set(assigned)
        def augment(y,seen):
            for z in sorted(G[f[y]]-fixed-seen):
                seen.add(z)
                if z not in assigned or augment(assigned[z],seen):
                    assigned[z]=y
                    return True
            return False
        for y in special:
            if y not in assigned.values():
                assert augment(y,set())
                augments+=1
        assert augments>0 and covered<=set(assigned)
        for z,y in assigned.items():
            f[special[y]]=z
    assert all(m[f[y]] in f.values() for y in C0)
    # Add degree-two columns in terminal arms. In the final F, F_0 is
    # still the initial subtree through all branch vertices and their rows.
    for i in range(r-p0):
        j0=i%len(ends)
        v=ends[j0]
        y=add_col(v)
        z=add_row(y)
        used=set(f.values())
        b=min(b for b in G[f[v]]&L if m[b] not in used)
        assert b not in used and m[b] in G[b]
        f[y]=b
        f[z]=m[b]
        ends[j0]=z
    c=len(T)-len(A)
    assert len(A)==r and c==r-g-1 and len(A)+c-1-t==c
    for i in range(g+1):
        x=sources[i%len(sources)]
        y=add_col(x)
        f[y]=min(G[f[x]]-set(f.values()))
    assert len(T)==2*r
    return dict(kind='chain',r=r,g=g,j=j,e=e,p0=p0,augments=augments,
                **certify(T,A,G,H,f))


def copies():
    for r in range(24,56,2):
        for j in range(3):
            yield i24(r,j)
    for g in range(3,11):
        for e in (0,1):
            for j in range(3):
                yield chain(g,e,j)


def directed():
    pairs=[(x,y) for x in range(4) for y in range(4) if x!=y]
    tests=[(2,[(0,1)]),(3,[(0,1),(0,2)]),(3,[(1,0),(2,0)]),
           (4,[(0,1),(2,1),(2,3)]),(4,[(0,1),(0,2),(0,3)]),
           (4,[(1,0),(2,0),(3,0)])]
    maps=list(permutations(range(4)))
    for mask in range(1<<len(pairs)):
        edges={arc for i,arc in enumerate(pairs) if mask>>i&1}
        checks=0
        for w,arcs in tests:
            if len(edges)>4*(w-2):
                assert any(all((f[x],f[y]) in edges for x,y in arcs) for f in maps)
                checks+=1
        yield dict(kind='directed',n=4,mask=mask,arcs=len(edges),checks=checks)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--jsonl',help='Optional file of all finite checks')
    args=ap.parse_args()
    c=list(copies())
    d=list(directed())
    print('copies',len(c),Counter(z['kind'] for z in c))
    print('host range',min(z['n'] for z in c),max(z['n'] for z in c))
    print('augmentations',sum(z.get('augments',0) for z in c))
    print('digraphs',len(d),'checks',sum(z['checks'] for z in d))
    if args.jsonl:
        with open(args.jsonl,'w',encoding='utf8') as f:
            for z in c+d:
                f.write(json.dumps(z,separators=(',',':'))+'\n')
