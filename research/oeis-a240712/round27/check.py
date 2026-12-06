"""Goldbach intersections and CRT cut bounds. Python standard library only."""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations
from math import isqrt, gcd
from pathlib import Path
import csv

TOP=48024
P=bytearray([1])*(TOP+1)
P[:2]=bytes(2)
for d in range(2,isqrt(TOP)+1):
    if P[d]:
        P[d*d::d]=bytes((TOP-d*d)//d+1)

def prime(v):
    return 2<=v<=TOP and P[v]!=0

def nbr(v,d):
    return prime(v-d) or prime(v+d)

anchors=[p for p in range(2,TOP-12) if prime(p) and nbr(p,6) and not nbr(p,12)]
small=(2,3,5,7,11,13,17)

@lru_cache(None)
def rough(v):
    return v>=2 and all(v==r or v%r for r in small)

@lru_cache(None)
def large(v):
    return tuple(r for r in range(19,isqrt(TOP)+1) if P[r] and r<v and v%r==0)

def cap(n,lo,hi,e,f,r,s):
    if r==s: return 0
    # p = 2n+e mod r, p = 2n+f mod s. Only odd p are eligible.
    mod=r*s
    a=(2*n+e+r*((f-e)*pow(r,-1,s)%s))%mod
    if a%2==0: a+=mod
    step=2*mod
    return (hi-a)//step-(lo-1-a)//step

def cut_bound(left,right,caps):
    # Min cut in a bipartite network; only aggregate counts and interval caps enter.
    graph=defaultdict(dict)
    source,sink=0,-1
    def edge(a,b,v):
        if v:
            graph[a][b]=v
            graph[b][a]=0
    for r,c in left.items():edge(source,r,c)
    for s,c in right.items():edge(-s,sink,c)
    for (r,s),c in caps.items():edge(r,-s,c)
    flow=0
    while True:
        parent={source:None}; queue=deque([source])
        while queue and sink not in parent:
            u=queue.popleft()
            for v,c in graph[u].items():
                if c and v not in parent:
                    parent[v]=u; queue.append(v)
        if sink not in parent:break
        k=sink;w=10**9
        while k!=source:
            j=parent[k];w=min(w,graph[j][k]);k=j
        k=sink
        while k!=source:
            j=parent[k];graph[j][k]-=w;graph[k][j]+=w;k=j
        flow+=w
    cut=sum(v for r,v in left.items() if r not in parent)
    cut+=sum(v for s,v in right.items() if -s in parent)
    cut+=sum(c for (r,s),c in caps.items() if r in parent and -s not in parent)
    assert cut==flow
    return cut

def assess(n, central, offsets):
    groups=defaultdict(list)
    for p in central:
        J=tuple(e for e in offsets if rough(2*n-p+e))
        if J:groups[J].append(p)
    best1=best2=exact=0
    for J,ps in groups.items():
        m=len(ps)
        counts={e:Counter(r for p in ps for r in large(2*n-p+e)
                           if r*r<=2*n+12) for e in J}
        loss=min(m,*(sum(c.values()) for c in counts.values()))
        loss2=loss
        for e,f in combinations(J,2):
            if not loss2:break
            L,R=counts[e],counts[f]
            pairs={(r,s):cap(n,ps[0],ps[-1],e,f,r,s) for r in L for s in R}
            loss2=min(loss2,cut_bound(L,R,pairs))
        actual=sum(any(prime(2*n-p+e) for e in J) for p in ps)
        assert 0<=m-loss<=m-loss2<=actual
        best1+=m-loss;best2+=m-loss2;exact+=actual
    return best1,best2,exact

def center(n):
    for h in (n-3,n,n+3):
        if any(P[p] and P[p+6] and P[2*h-p] and P[2*h-p-6] for p in range(2,h-5)):
            return True
    return False

def experiment(n,selection):
    if selection=='first32':
        chosen=anchors[:32]
    else:
        # Pool size grows with n; never inspect actual primality to rank the right sides.
        w=isqrt(n); end=2*n-2
        chosen=[]
        for p in anchors:
            if p>end:break
            q=2*n-p
            if rough(q) and (rough(q-12) or rough(q+12)):
                chosen.append(p)
                if len(chosen)==w:break
    base=[p for p in chosen if prime(2*n-p)]
    # Explicit Goldbach lists as an independent check of the directed endpoint tests.
    G=lambda t:{p for p in chosen if prime(t-p)}
    central=G(2*n)
    neg,pos=central&G(2*n-12),central&G(2*n+12)
    mi=assess(n,base,(-12,12))
    anyq=assess(n,base,(-12,-6,6,12))
    assert mi[-1]==len(neg|pos)
    return (len(chosen),len(base),len(neg),len(pos),len(neg&pos),*mi,*anyq)

def run():
    out=Path(__file__).parent
    details=[]
    for label,domain in [('R26',range(22001,23001)),('fresh',range(23001,24001))]:
        centers=sum(center(n) for n in domain)
        print(label,'centers',centers,flush=True)
        for rule in ('first32','screened'):
            records=[experiment(n,rule) for n in domain]
            cols=list(zip(*records))
            yes=[sum(v>0 for v in c) for c in cols[5:]]
            sums=[sum(c) for c in cols[5:]]
            gains=[sum(a<b for a,b in zip(cols[j],cols[j+1])) for j in (5,8)]
            details.append([label,rule,len(records),*yes,*sums,*gains])
            print(label,rule,yes,sums,gains,flush=True)
            for j in (5,8):
                x=next(((n,row[j:j+3]) for n,row in zip(domain,records) if row[j]<row[j+1]),None)
                print('first strict',j,x,flush=True)
    with (out/'results.csv').open('w') as f:
        w=csv.writer(f)
        labels=['mixed_marginal','mixed_cut','mixed_exact','either_marginal','either_cut','either_exact']
        w.writerow(['range','pool','targets',*['positive_'+s for s in labels],
                    *['sum_'+s for s in labels],'strict_mixed','strict_either'])
        w.writerows(details)

if __name__=='__main__':
    run()
