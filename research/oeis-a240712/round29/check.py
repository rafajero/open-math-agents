"""R29 reproducible audit. Factor labels are signed by partner, positive for b."""
import csv
import importlib.util
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path

OUT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('round26check', OUT.parent/'round26/check.py')
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
LIMIT = 52050
divs = [[] for _ in range(LIMIT+1)]
prime = bytearray([1])*(LIMIT+1)
prime[:2] = bytes(2)
for p in range(2,isqrt(LIMIT)+1):
    if prime[p]:
        for x in range(p*p,LIMIT+1,p):
            prime[x] = 0
            divs[x].append(p)
A = [a for a in range(2,LIMIT-6) if prime[a] and prime[a+6]]
def rough(x,y):
    return x>=2 and (not divs[x] or divs[x][0]>y)

def rows_at(S,anchors,y):
    return [(a,tuple(sorted(divs[b]+[-p for p in divs[b+12]]))) for a in anchors
            if (b:=S-a)>=2 and rough(b,y) and rough(b+12,y)]

def actual(S,anchors):
    return sum(1 for a in anchors if S-a>=2 and prime[S-a] and prime[S-a+12])

def forest_test(S,anchors):
    inventory=rows_at(S,anchors,17)
    rows=[labels for _,labels in inventory]
    total,saving,edges=old.forest(rows)
    discounts=Counter()
    for labels in rows:
        for p in labels: discounts[p]+=len(labels)-1
    raw=len(rows)-total
    star=raw+max(discounts.values(),default=0)
    forest=raw+saving
    exact=actual(S,anchors)
    assert raw<=star<=forest<=exact==sum(not labels for labels in rows)
    # Every induced forest subtracts one credit per edge present in that row.
    components=[len(labels)-sum(p in labels and q in labels for p,q,_ in edges)
                for labels in rows if labels]
    assert min(components,default=1)>=1 and exact-forest==sum(k-1 for k in components)
    return raw,star,forest,exact,inventory,edges

def has_center(k):
    for a in A:
        if a>k-6: break
        if prime[2*k-a] and prime[2*k-a-6]: return True
    return False

def write(name,header,rows):
    with (OUT/name).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(header);w.writerows(rows)

def band(lo,hi):
    results=[];diagnostics=[];frequency=Counter()
    for n in range(lo,hi+1):
        assert all(any(has_center(k+i) for i in (-3,0,3)) for k in (n,n+3))
        sums=[2*n-18+6*j for j in range(5)]
        hits=[actual(s,A[:32]) for s in sums]
        if any(hits[1:4]): frequency['common']+=1;continue
        k=(hits[0]>0,hits[4]>0)
        frequency[{(1,1):'extremes',(1,0):'lower',(0,1):'upper',(0,0):'neither'}[k]]+=1
        if not all(k):continue
        margins=[]
        for S in (sums[0],sums[4]):
            raw,star,forest,exact,rows,edges=forest_test(S,A[:32])
            margins.append((raw,star,forest,exact))
            for a,labels in rows:
                diagnostics.append((n,S,a,S-a,' '.join(map(str,labels)),
                                    ' '.join(f'{p}:{q}' for p,q,_ in edges if p in labels and q in labels)))
        results.append((n,*margins[0],*margins[1]))
    print(lo,hi,dict(frequency),'both raw/star/forest/exact',
          [sum(min(t[1+j],t[5+j])>0 for t in results) for j in range(4)])
    return results,diagnostics

def cubert(x):
    y=0
    while (y+1)**3<=x:y+=1
    return y

def cube_test():
    totals=Counter();linecounts=Counter()
    for n in range(25001,26001):
        sums=[2*n-18+6*j for j in range(5)]
        y=cubert(sums[-1]+12)
        pool=[]
        for a in A:
            if a>sums[-1]-2:break
            if any(rough(s-a,17) and rough(s-a+12,17) for s in sums):
                pool.append(a)
                if len(pool)==isqrt(n):break
        for name,anchors in [('fixed32',A[:32]),('adaptive',pool)]:
            lines=[]
            for S in sums:
                rows=rows_at(S,anchors,y)
                assert all(sum(p>0 for p in row)<=1 and sum(p<0 for p in row)<=1 for _,row in rows)
                if n in (25001,25137,25500,26000):
                    # Independent CRT-style evaluation on left bases, including the square cutoffs.
                    qr=[p for p in range(y+1,isqrt(S+12)+1) if prime[p]]
                    for a,labels in rows:
                        b=S-a
                        by_residue=[p for p in qr if p*p<=b and a%p==S%p]
                        by_residue += [-p for p in qr if p*p<=b+12 and a%p==(S+12)%p]
                        assert tuple(sorted(by_residue))==labels
                singles=sum(len(row) for _,row in rows)
                pairs=[row for _,row in rows if len(row)==2]
                assert all(abs(p)!=abs(q) for p,q in pairs)
                short=sum(max(map(abs,row))<=2*y for row in pairs)
                base=len(rows)-singles
                exact=actual(S,anchors)
                assert base+len(pairs)==exact
                lines.append((base,base+short,exact))
            for k in range(3):
                flags=[v[k]>0 for v in lines]
                linecounts[name,k]+=sum(flags)
                totals[name,k]+=any(flags[1:4]) or (flags[0] and flags[-1])
    report=[(name,k,linecounts[name,k],totals[name,k]) for name in ('fixed32','adaptive') for k in range(3)]
    write('cube.csv',('catalog','credit_0_none_1_small_2_all','positive_sums_of_5000','covered_pairs_of_1000'),report)
    print('cube pointwise estimates',report)

if __name__=='__main__':
    data,detail=band(24001,25000)
    missing=[t for t in data if min(t[3],t[7])<=0]
    assert len(data)==12 and sum(min(t[2],t[6])>0 for t in data)==5
    if missing:
        for n,*_ in missing:
            for s in (2*n-18,2*n+6):
                _,_,f,_,rows,_=forest_test(s,A[:32])
                if f>0:continue
                labels=[r for _,r in rows]
                opts=[]
                for p in {p for r in labels for p in r}:
                    rest=[r for r in labels if p not in r]
                    cost,save,_=old.forest(rest)
                    opts.append((len(rest)-cost+save,p))
                print('pivot',n,s,max(opts))
    else:
        new,more=band(25001,26000);data+=new;detail+=more
    write('extremes.csv',('n','lo_raw','lo_star','lo_forest','lo_exact','hi_raw','hi_star','hi_forest','hi_exact'),data)
    write('anchors.csv',('n','sum','a','b','signed_divisors','credited_edges'),detail)
    cube_test()
