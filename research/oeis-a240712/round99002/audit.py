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
assert [r['n'] for r in rows]==list(range(76551,96551))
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
