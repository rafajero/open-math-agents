"""R26 matched controls and overlap-adjusted prime-divisor counts, using only stdlib."""
import csv
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path
from statistics import median

OUT = Path(__file__).parent
LIMIT = 22000
BOUND = 2*23000+24
spf = list(range(BOUND+1))
for d in range(2,isqrt(BOUND)+1):
    if spf[d] == d:
        for v in range(d*d,BOUND+1,d):
            if spf[v] == v:
                spf[v] = d

def prime(v):
    return 2 <= v <= BOUND and spf[v] == v

def neighbors(v,d):
    return prime(v-d) or prime(v+d)

anchors = [p for p in range(2, 2*23000) if prime(p) and neighbors(p,6) and not neighbors(p,12)]
right = sum(1 << q for q in range(2,2*LIMIT) if prime(q) and neighbors(q,12) and not neighbors(q,6))
totals = 0
for p in anchors:
    totals |= right << p
zeros = {n for n in range(301,LIMIT+1) if not (totals >> (2*n)) & 1}
assert len(zeros) == 41 and max(zeros)==1588

def centers(n):
    profiles, all_supports = [], set()
    for k in (n-3,n,n+3):
        partitions = {p for p in range(2,k+1) if prime(p) and prime(2*k-p)}
        support = {tuple(sorted({p,p+6,2*k-p,2*k-p-6})) for p in partitions if p+6 in partitions}
        profiles.append(len(support))
        all_supports |= support
    return (*profiles,len(all_supports))

def matched():
    data, diffs, controls = [], [], set()
    for n in sorted(zeros):
        lo = next((t for t in range(n-5,300,-5) if t not in zeros),None)
        hi = next(t for t in range(n+5,LIMIT+1,5) if t not in zeros)
        near = [t for t in [lo,hi] if t is not None]
        for t in [n]+near:
            data.append((n,'zero' if n==t else 'control',t,*centers(t)))
        controls.update(near)
        diffs.append(centers(n)[-1]-sum(centers(t)[-1] for t in near)/len(near))
    with (OUT/'centers.csv').open('w') as f:
        w=csv.writer(f);w.writerow(['zero','role','n','left','middle','right','union']);w.writerows(data)
    with (OUT/'supports.csv').open('w') as f:
        w=csv.writer(f);w.writerow(['n','center_index','p','q','p_plus6','q_minus6'])
        for n in sorted(zeros | controls):
            nrows=0
            for k in (n-3,n,n+3):
                for p in range(2,k-5):
                    q=2*k-p
                    if all(prime(t) for t in (p,q,p+6,q-6)):
                        w.writerow([n,k,p,q,p+6,q-6]);nrows+=1
            assert nrows==sum(centers(n)[:3])
    print('controls',len(controls),len(data)-len(zeros),'zero-minus-control',sum(x<0 for x in diffs),sum(x==0 for x in diffs),sum(x>0 for x in diffs),'median',median(diffs))
    print('weakest',sorted((centers(n)[-1],n,centers(n)[:3]) for n in zeros)[:5])
    return controls

def forest(rows):
    counts, overlap = Counter(), Counter()
    for rs in rows:
        counts.update(rs)
        overlap.update(combinations(rs,2))
    parent={r:r for r in counts}
    def root(v):
        while parent[v]!=v:
            parent[v]=parent[parent[v]]
            v=parent[v]
        return v
    saving=0;edges=[]
    for (r,s),w in sorted(overlap.items(),key=lambda t:(-t[1],t[0])):
        x,y=root(r),root(s)
        if x!=y:
            parent[y]=x;saving+=w;edges.append((r,s,w))
    return sum(counts.values()), saving, edges

def debit(n, width, z=17):
    chosen=[p for p in anchors if p <= 2*n-2][:width]
    divisors=[r for r in range(2,isqrt(2*n+12)+1) if prime(r)]
    rows=[]
    values=[]
    for p in chosen:
        q=2*n-p
        for e in (-12,12):
            v=q+e
            if v<2:
                continue
            # Residue classes on the known left endpoint. No right primality input.
            rs=tuple(r for r in divisors if
                     (q>r and p%r==(2*n)%r) or (v>r and p%r==(2*n+e)%r))
            if rs and rs[0]<=z:
                continue
            rows.append(rs)
            values.append((q,v))
    raw_cost,saving,edges=forest(rows)
    raw=len(rows)-raw_cost
    adj=raw+saving
    split=adj
    best=None
    if adj<=0:
        for pivot in sorted({r for rs in rows for r in rs}):
            rest=[rs for rs in rows if pivot not in rs]
            cost,discount,_=forest(rest)
            val=len(rest)-cost+discount
            if val>split:
                best,split=pivot,val
    good=sum(prime(q) and prime(v) for q,v in values)
    assert raw<=adj<=split<=good
    assert good==sum(not rs for rs in rows)
    return len(rows),raw,adj,good,edges,split,best

def benchmark(group,targets,width):
    wins=Counter();example=None
    for n in sorted(targets):
        D,raw,adj,good,edges,split,pivot=debit(n,width)
        wins.update({'raw':raw>0,'forest':adj>0,'split':split>0,'exact':good>0})
        if example is None and raw<=0<adj:
            example=(n,D,raw,adj,good,edges)
    return (group,len(targets),width,*[wins[k] for k in ('raw','forest','split','exact')]),example

if __name__=='__main__':
    controls=matched();rows=[]
    for group,targets in [('zeros',zeros),('controls',controls),('comparison',range(21001,22001)),('fresh',range(22001,23001))]:
        for width in [4,8,16,32]:
            row,ex=benchmark(group,targets,width);rows.append(row);print(row,'first gain',ex[:5] if ex else None)
    with (OUT/'debits.csv').open('w') as f:
        w=csv.writer(f);w.writerow(['group','size','first_anchors','raw_positive','forest_positive','split_positive','exact_positive']);w.writerows(rows)


def audit():
    from math import gcd
    from statistics import median
    qs=[q for q in range(30,829) if prime(q) and
        sum(gcd(q+d,510510)==1 for d in (-12,-6,6,12))>=3]
    assert (len(qs),[q for q in qs if not neighbors(q,6)]) == (30,[431])
    remain=[]; reranks=[]
    primes=set(v for v in range(2,BOUND+1) if prime(v))
    for n in range(22001,23001):
        # Independent first-success rank for the whole pure-6 endpoint sequence.
        idx=next((j for j,p in enumerate(anchors,1) if p<=2*n-2 and
                 (q:=2*n-p) in primes and (q-12 in primes or q+12 in primes)),None)
        if idx is None or idx>32:
            remain.append(n);reranks.append(idx)
        # Test for a separated six-center independently using both partitions.
        assert any(p+6 <= k and p+6 in primes and 2*k-p in primes and 2*k-p-6 in primes
                   for k in (n-3,n,n+3) for p in range(2,k-5) if p in primes)
    print('fresh outside E6',1000,'missed by first 32',len(remain),'rank min median max',
          min(reranks),median(reranks),max(reranks))
    assert all(prime(v) for v in (541,547,8039))
    print('4290', [(8039+d,spf[8039+d]) for d in (-12,-6,6,12)])
    print('cutoff17',len(qs),'pure12',[q for q in qs if not neighbors(q,6)])
    for lo,hi in [(21001,22000),(22001,23000)]:
        fixes=[]
        for n in range(lo,hi+1):
            _,raw,adj,good,_,split,pivot=debit(n,32)
            if adj<=0<split:
                fixes.append((n,raw,adj,split,good,pivot))
        print('pivot fixes',fixes)


if __name__=='__main__':
    audit()
