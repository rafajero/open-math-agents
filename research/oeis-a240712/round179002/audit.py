"""Independent check of the frozen criterion and the homogeneous witnesses."""
import csv
from math import isqrt
from pathlib import Path
from functools import cache
import numpy as np
D=Path(__file__).parent
def read(name):
    with (D/(name+'.csv')).open() as f:
        return [{k:int(v) for k,v in row.items()} for row in csv.DictReader(f)]
N=176550
p=np.ones(2*N+26,dtype=bool)
p[:2]=False
for d in range(2,isqrt(len(p))+1):
    if p[d]:p[d*d::d]=False
ends=np.flatnonzero(p & (np.roll(p,12)|np.roll(p,-12)))
rough=np.ones(len(p),dtype=bool)
for d in range(2,24):
    if p[d]:rough[2*d::d]=False
history=read('history');fresh=read('fresh')
assert len(history)==342 and [r['n'] for r in fresh]==list(range(156551,176551))
for row in history+fresh:
    n=row['n'];b=ends[ends.searchsorted((n+1)//2):ends.searchsorted(3*n//2,side='right')]
    b=b[rough[2*n-b]]
    # Original components with exactly two anchors. Neither can extend to a third.
    match=np.isin(b+12,b)&~np.isin(b-12,b)&~np.isin(b+24,b)
    y=2*n-b[match]
    assert np.count_nonzero(p[y]&p[y-12])==row['second']
    assert row['old']+row['second']==row['margin']<=row['full']
ws=read('homogeneous')
assert [r['n'] for r in ws]==[r['n'] for r in fresh]
for r in ws:
    n,a,b,aa,bb=(r[k] for k in ['n','a','p','a+6','p-6'])
    assert a+b==2*n and aa==a+6 and bb==b-6 and p[[a,b,aa,bb]].all()
for label,rs in [('history',history),('fresh',fresh)]:
    print(label,len(rs),[(k,sum(r[k]>0 for r in rs),min((r[k],r['n']) for r in rs)) for k in ('old','second','margin','full')])
print('passes',*[sum(r[k] for r in fresh) for k in ('pass1','pass2','cut37')])
