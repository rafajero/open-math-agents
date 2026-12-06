"""Exact finite search for the round-18 separated rectangles and their repairs."""
import csv
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
import numpy as np

root=Path(__file__).parent
ranges=[(301,2000),(10001,11000)]
prime=np.ones(2*ranges[-1][1]+32,dtype=bool)
prime[:2]=False
for d in range(2,isqrt(len(prime)-1)+1):
    if prime[d]:prime[d*d::d]=False
masks=sum(prime[6*i:len(prime)-18+6*i].astype(int)<<i for i in range(4))
def bits(u):return {i for i in range(4) if u>>i&1}
def evaluate(u,v):
    A,B=bits(u),bits(v)
    rows=[{i for i in A if h+1-i in B} for h in range(5)]
    counts=tuple(map(len,rows))
    center=any(i+d in r for h,r in enumerate(rows) for i in r for d in ((1,2) if h==2 else (abs(2-h),)))
    def neigh(A,i,d):return i-d in A or i+d in A
    mixed=any(3-i in B and ((neigh(A,i,1) and neigh(B,3-i,2)) or
        (neigh(A,i,2) and neigh(B,3-i,1))) for i in A)
    return counts,center,mixed
mdata=[evaluate(u,v) for u in range(16) for v in range(16)]
def le(a,b):return all(x<=y for x,y in zip(a,b))
def frontier(bad):
    safe=sorted(set(bad))
    maxima=[a for a in safe if not any(a!=b and le(a,b) for b in safe)]
    def forces(p):return not any(le(p,b) for b in maxima)
    triggers=[a for a in product(*(range(k+1) for k in (2,3,4,3,2))) if forces(a) and
        all(not forces(tuple(v-(i==j) for j,v in enumerate(a))) for i,x in enumerate(a) if x)]
    return maxima,triggers,forces
C,CT,cf=frontier(p for p,c,m in mdata if not c)
M,MT,mf=frontier(p for p,c,m in mdata if not(c or m))
print('C max',C,'M max',M,'C triggers',CT,'M triggers',MT)
print('masks',Counter((c,m) for p,c,m in mdata),'max scores',max(map(sum,C)),max(map(sum,M)))
def save(name,header,rows):
    with (root/name).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(header);w.writerows(rows)
save('frontiers.csv',['test','frontier','a','b','c','d','e'],
     [(test,kind,*p) for test,maxima,triggers in [('center',C,CT),('center_or_mixed',M,MT)] for kind,seq in [('max_bad',maxima),('min_trigger',triggers)] for p in seq])
def near(n,d):
    for h in (0,-d//2,d//2):
        m=n+h
        for x in range(2,m-d+1):
            y=2*m-x-d
            if all(prime[t] for t in (x,x+d,y,y+d)):return (m,x,y)
def diag(n):
    for g in (3,6):
        for r in range(g):
            for s in (0,g,2*g):
                x=n-r-s
                if all(prime[x+i] for i in (0,2*g,2*r,2*r+2*g)):return (g,r,s)
def mixed_cert(n):
    for x in np.flatnonzero(prime[:2*n-1]&prime[6:2*n+5]):
        for j in range(4):
            y=2*n-x-6*j
            if y>=2 and prime[y] and prime[y+12]:return (x,y,j)
def exact_local(n,x):
    y=2*n-x-18;S={z+6*i for z in (x,y) for i in range(4) if prime[z+6*i]}
    return any(2*n-p in S and any(p+d in S for d in (-6,6)) and any(2*n-p+d in S for d in (-12,12)) for p in S)
look=np.array([[sum(p),cf(p),mf(p),c,m] for p,c,m in mdata],dtype=int)
summary=[];residual=[]
for lo,hi in ranges:
    for n in range(lo,hi+1):
        xs=np.arange(2,n-17);ys=2*n-18-xs
        keys=16*masks[xs]+masks[ys];values=look[keys]
        best=int(values[:,0].max());x=int(xs[np.argmax(values[:,0])])
        cert=[int(xs[i[0]]) if len(i) else 0 for col in range(1,5) for i in [np.flatnonzero(values[:,col])]]
        # Finite boundary correction: neighbors crossing lists require y−x≤30.
        exact=cert[-1] or next((int(a) for a,b in zip(xs[-7:],ys[-7:]) if b-a<=30 and exact_local(n,int(a))),0)
        summary.append((n,best,x,*cert,exact))
        if best<8:
            c6,c12,di,mx=near(n,6),near(n,12),diag(n),mixed_cert(n)
            residual.append((n,best,x,*((' '.join(map(str,t)) if t else '') for t in (c6,c12,di,mx)),*cert,exact))
    sub=summary[-(hi-lo+1):];fail=[r for r in sub if r[1]<8]
    print('range',lo,hi,'max histogram residual',Counter(r[1] for r in fail),'first',fail[:5])
    print('on failures: profC,profCM,directC,directM,exactM',*[sum(bool(r[i]) for r in fail) for i in range(3,8)],'union',sum(bool(r[5] or r[7]) for r in fail))
save('targets.csv',['n','max','max_base','profile_center_base','profile_union_base','center_base','mixed_base','mixed_base_including_boundary'],summary)
save('residual.csv',['n','max','max_base','center6_m_x_y','center12_m_x_y','diag_g_r_s','mixed_x_y_j','profile_center_base','profile_union_base','center_base','mixed_base','mixed_base_including_boundary'],residual)
