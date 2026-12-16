"""P64: explicit local example and a successful omission. Python >= 3.10."""
from itertools import combinations
from collections import Counter,deque
import argparse,json
from pathlib import Path

def myc(G):
    n=len(G)
    return ([S|{n+t for t in S} for S in G]+[S|{2*n} for S in G]+[set(range(n,2*n))])

def verify(m,details=False):
    assert m>=2
    r=2*m+1
    n=r+2
    hubs={0,1}
    leaf=set(range(2,2+2*m,2))
    G=[set(range(n))-{i} for i in range(2)]+[hubs|{2+(j-1)%r,2+(j+1)%r} for j in range(r)]
    arms=[{0},{1},leaf]
    for _ in range(3):
        arms=[S|{n+i for i in S} for S in arms]
        G=myc(G)
        n=len(G)
    W=set(range(n))
    assert all(i not in S and all(i in G[j] for j in S) for i,S in enumerate(G))
    X=set.union(*arms)
    H=W-X
    seeds=[{0},{1},leaf]
    for a,S in enumerate(arms):
        for v in S:
            assert not G[v]&S
            assert all(G[v]&T for b,T in enumerate(seeds) if a!=b)
    assert all(all(G[v]&S for S in arms) for v in H)
    def lift(L):
        k=len(L)
        B=[set(range(k))-{i} for i in range(k)]
        N=r+2
        for _ in range(3):
            L=L+[v+N for v in L]+[2*N]
            B=myc(B)
            N=2*N+1
        assert len(set(L))==len(B)
        assert all(G[v]&set(L)=={L[j] for j in B[i]} for i,v in enumerate(L))
        return set(L)
    assert lift([r,r+1])<=H
    C=lift([0,r,r+1])
    h=3
    assert h in H and C<=((H-{h})|arms[0])
    T={1,2,h}
    assert T<=W-C and all(T-{v}<=G[v] for v in T)
    def path(domain,B,i,j):
        p={v:None for v in sorted(domain&B) if g[v]==i}
        queue=deque(p)
        while queue:
            v=queue.popleft()
            if v in B and g[v]==j:
                P=[]
                while v is not None:
                    P.append(v)
                    v=p[v]
                P.reverse()
                assert set(P)<=domain and len(set(P))==len(P) and len(P)%2==0
                assert P[0] in B and P[-1] in B and g[P[0]]==i and g[P[-1]]==j
                assert all(b in G[a] for a,b in zip(P,P[1:]))
                return P
            for t in sorted((domain&G[v])-p.keys()):
                p[t]=v
                queue.append(t)
        raise AssertionError('no path')
    loc=Counter()
    both=Counter()
    rows=[]
    independent=(H|arms[0])-C
    assert independent<=H and h in independent and len(independent)==8*(m-1)
    assert all(not G[v]&independent for v in independent)
    assert (H|arms[0])-independent==C
    covered=set()
    selected=0
    colors=set(range(5))
    for w in sorted(leaf):
        Q={0,1,w}
        assert all(Q-{v}<=G[v] for v in Q)
        g=[None,None]+[None if t==w else ((t-w)%r-1)%2 for t in range(2,r+2)]
        for a in range(2,5):
            g.extend([a]*len(g)+[0])
        assert len(g)==n and {g[v] for v in H}==colors
        assert all(g[v]!=g[u] for v in W-Q for u in G[v]-Q)
        common=set.intersection(*(G[v] for v in Q))
        assert {g[v] for v in common}==colors and all(not G[v]&common for v in common)
        if common<=independent:
            covered |= common
            selected += 1
        for i,j in combinations(range(5),2):
            pair={v for v in W-Q if g[v] in (i,j)}
            D=H-pair
            F=colors-{i,j}
            assert {g[v] for v in D}==F
            shared=path(pair,common,i,j)
            assert len(shared)>=4
            both[len(shared)+1]+=1
            individual=[]
            for x,S in zip((0,1,w),arms):
                R=(H-D)|{v for v in S if F<={g[y] for y in G[v]&D}}
                assert x in R and R-{x}<=pair
                P=path(R-{x},G[x],i,j)
                for L in [P,shared]:
                    assert x not in L and L[0] in G[x] and L[-1] in G[x]
                loc[len(P)+1]+=1
                individual.append(dict(x=x,path=P))
            rows.append(dict(id=f'Q{w}-{i}{j}',Q=sorted(Q),pair=[i,j],shared=shared,arms=individual))
    assert sum(loc.values())==30*m and sum(both.values())==10*m
    assert selected==m-2 and (m==2 or covered==independent)
    if details:
        Path('cases.json').write_text(json.dumps(dict(m=m,independent=sorted(independent),cases=rows,omitted=h,six=sorted(C),three=sorted(T)),separators=(',',':'))+'\n')
    print(json.dumps(dict(m=m,independent=len(independent),inside_triangles=selected,vertices=n,edges=sum(map(len,G))//2,X=len(X),H=len(H),
        triangles_selected=m,pair_paths=sum(both.values()),shared_closed_lengths=both,
        local_cycles=sum(loc.values()),local_lengths=loc,omitted=h,six_size=len(C),three=sorted(T)),
        indent=2,sort_keys=True))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('m',type=int,nargs='?',default=44)
    parser.add_argument('--details',action='store_true')
    args=parser.parse_args()
    if not __debug__: raise RuntimeError('assertions required')
    verify(args.m,args.details)
