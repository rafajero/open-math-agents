"""Independent finite checks for Root.md, @rafajero with Codex. Python 3."""
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
import argparse
import json


def profiles():
    """All 5-vertex labeled hosts with H={0,1,2}, independent of median."""
    V = set(range(5))
    H = {0, 1, 2}
    pairs = list(combinations(sorted(V), 2))
    tails = {x: list(permutations(sorted(V-{x}))) for x in V}
    N = len(tails[0])
    for mask in range(1 << len(pairs)):
        G = [set() for _ in V]
        for i,(x,y) in enumerate(pairs):
            if mask >> i & 1:
                G[x].add(y)
                G[y].add(x)
        def stars(x,t):
            return [{y} | set(A) for y in G[x] for A in
                    combinations(sorted((G[y] & H)-{x}), t if y not in H else 0)]
        A = {x:stars(x,1) for x in H}
        B = {x:stars(x,2) for x in H}
        F = {x:[a|b for a in A[x] for b in B[x] if not a&b] for x in H}
        E = {y:[{x}|a for x in G[y]&H for a in A[x] if y not in a] for y in V}
        def costs(x,M,placements):
            # Count bad marks strictly before, then through, first support.
            # Include all marks in both counts if support never occurs.
            bad = Counter()
            pivotal = 0
            for tail in tails[x]:
                S = set()
                for y in tail:
                    S.add(y)
                    if any(a<=S for a in placements):
                        pivotal += y in M
                        break
                    if y in M:
                        bad[y] += 1
            return bad,sum(bad.values()),pivotal
        extended = sum(costs(y,G[y]&H,E[y])[1] for y in V)
        cnt = Counter()
        for x in H:
            a,ba,ra = costs(x,G[x],A[x])
            b,bb,rb = costs(x,G[x],B[x])
            _,bf,rf = costs(x,G[x],F[x])
            assert bf <= ba+bb+min(ra,rb)
            assert bf+rf <= ba+ra+bb+rb
            cnt['charged'] += ba + ra
            cnt['saved_pivotal'] += N - ra
            cnt['strict_glue'] += min(ra,rb) < N and bool(G[x])
            cnt['root_checks'] += 1
            for t,cost in [(1,a),(2,b)]:
                for y in G[x]:
                    if y in H:
                        assert cost[y] == 0
                    else:
                        a1=Fraction(1,1+len(G[x]&H))
                        a2=Fraction(t,len(G[y]&H))
                        assert cost[y] <= N*min(a1,a2)
                        cnt['mark_checks'] += 1
                        cnt['better_high'] += a1 < a2 and a1 < 1
                        cnt['better_low'] += a2 < a1
        assert extended <= cnt['charged']
        yield dict(kind='prefix',n=5,mask=mask,permutations_per_head=N,
                   extended=extended,**cnt)


def example(j,q):
    """The balanced family and a version with two distinguished tips."""
    assert j>=2 and q in (1,2)
    a=b=12*j
    W=24*j
    k=W-1
    c=u=7*j
    m=u+c
    n=2*m
    p=a-1
    s=m-b-2
    P=5*j
    gap=p*u*(P+q)-p*q*W-(p*u+P*W)*s
    assert gap==12*j**3+183*j*j+3*j-(q-1)*(12*j-1)*17*j > 0
    T=[set() for _ in range(W)]
    G=[set() for _ in range(n)]
    def edge(J,x,y):
        assert x!=y and x not in J[y]
        J[x].add(y)
        J[y].add(x)
    # Build c-q joining vertices and q extra tips. The first q-1 joins
    # meet three original vertices each. All others subdivide a single edge.
    z=0
    for i in range(c-q):
        edge(T,z,u+i)
        for _ in range(1+int(i<q-1)):
            z+=1
            edge(T,z,u+i)
    assert z==u-1
    for i in range(q):
        edge(T,i,m-1-i)
    for i in range(P):
        edge(T,m+i,m-1-i%q)
    mandatory=[i for i in range(u) if len(T[i])==1]
    assert len(mandatory)<=P
    for i in range(P):
        edge(T,m+P+i,mandatory[i] if i<len(mandatory) else (3*i+1)%u)
    A=set(range(u))|set(range(m,m+P))
    C=set(range(u,m))
    assert len(A)==a and W-len(A)==b
    assert all((x in A)!=(y in A) for x in range(W) for y in T[x])
    reach=[0]
    seen=set(reach)
    for x in reach:
        for y in T[x]-seen:
            seen.add(y)
            reach.append(y)
    assert len(seen)==W and sum(map(len,T))==2*k
    assert [i for i in range(W) if len(T[i])>=2]==list(range(m))
    tips=[x for x in C if len(T[x]&set(range(m)))==1]
    assert len(tips)==q and sum(len(T[x])-1 for x in tips)==P
    assert 2*m>k+6 and s>0 and 3*a>k+4 and b<20*(n-W)
    # H with all edges across two equal internal parts. Omit the first
    # two cyclic distances within each part and skew one external row.
    for x,y in combinations(range(m),2):
        if x//u != y//u or min((x-y)%u,(y-x)%u)>2:
            edge(G,x,y)
    d=k-(m-5)
    assert d<m
    for x in range(m):
        for z in range(d):
            edge(G,x,m+(x+z+int(x==0))%m)
    H=set(range(m))
    assert {x for x in range(n) if len(G[x])>=k}==H
    assert all(len(G[x])==k and len(G[x]&H)==m-5 for x in H)
    assert min(len(G[y]) for y in range(m,n))==d-1
    assert n==2*len(H)
    # The older column deficit alone does not suffice on these hosts.
    deficit=sum(max(0,(u-1 if x in H else p)-len(G[x]&H)) for x in range(n))
    assert deficit<=s*m
    f=list(range(m))
    used=set(f)
    for i in range(m,W):
        assert len(T[i])==1
        parent=next(iter(T[i]))
        f.append(min(G[f[parent]]-used))
        used.add(f[-1])
    edges=[(x,y) for x in range(W) for y in sorted(T[x]) if x<y]
    assert len(used)==W and all(f[y] in G[f[x]] for x,y in edges)
    return dict(kind='copy',j=j,q=q,P=P,k=k,n=n,a=a,b=b,u=u,c=c,m=m,
                gap=gap,s=s,deficit=deficit,old_slack=s*m,T=edges,f=f)


def copies():
    for j in range(2,26):
        for q in (1,2):
            yield example(j,q)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--jsonl',help='Optional file of all finite checks')
    args=ap.parse_args()
    p=list(profiles())
    e=list(copies())
    print('hosts',len(p),'copies',len(e),'orders',min(x['n'] for x in e),max(x['n'] for x in e))
    print({k:sum(x.get(k,0) for x in p) for k in
           ('root_checks','mark_checks','strict_glue','better_high','better_low')})
    if args.jsonl:
        with open(args.jsonl,'w',encoding='utf8') as f:
            for row in p+e:
                f.write(json.dumps(row,separators=(',',':'))+'\n')

if __name__=='__main__':
    main()
