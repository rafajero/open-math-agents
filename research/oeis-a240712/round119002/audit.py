from pathlib import Path
from math import isqrt
from functools import cache
import csv
D=Path(__file__).parent
@cache
def prime(x):
    return x>=2 and all(x%i for i in range(2,isqrt(x)+1))
def near(b,g):
    return prime(b-g) or prime(b+g)
def read(name):
    with (D/(name+'.csv')).open() as f:
        return [{k:int(v) for k,v in r.items()} for r in csv.DictReader(f)]
rows=read('mixed')
assert [r['n'] for r in rows]==list(range(96551,116551))
for r in rows:
    n=r['n'];b=r['witness']
    assert 0<=r['R']<=r['removable'] and (b>0)==(r['R']>0)
    if b:
        p=2*n-b
        assert (n+1)//2<=b<=3*n//2 and prime(b) and prime(p) and near(b,12) and near(p,6)
h=read('homogeneous')
assert len(h)==len(rows) and all(t['n']==r['n'] for t,r in zip(h,rows))
for r in h:
    n,b,p,c,q=r.values()
    assert b+p==c+q==2*n and c-b==p-q==6 and all(map(prime,(b,p,c,q)))
# Independent factorization and anchor inventory, separate from the frozen scan.
import numpy as np
top=3*116550//2
small=[d for d in range(2,isqrt(top)+1) if prime(d)]
anchors=np.array([b for b in range(2,top+1) if prime(b) and near(b,12)])
levels=(1,5,13,23)
excess=np.zeros((len(levels),top+1),dtype=np.int16)
for y in range(96551//2,top+1):
    if prime(y):continue
    factors=[d for d in small if d*d<=y and y%d==0]
    assert factors
    for i,z in enumerate(levels):
        if factors[0]>z:excess[i,y]=len(factors)-1
truth=np.array([prime(y) for y in range(top+1)])
for row in read('lower'):
    n=row['n']
    yy=2*n-anchors[anchors.searchsorted((n+1)//2):anchors.searchsorted(3*n//2,'right')]
    K=int(truth[yy].sum());assert K==row['K']
    for i,z in enumerate(levels):assert K-int(excess[i,yy].sum())==row['B'+str(z)]
