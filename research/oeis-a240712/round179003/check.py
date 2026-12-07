from pathlib import Path
from functools import cache
from math import isqrt
import csv
D=Path(__file__).parent
@cache
def P(v):return v>=2 and all(v%k for k in range(2,isqrt(v)+1))
def near(x,g):return P(x+g) or P(x-g)
def rows(f):
    with (D/(f+'.csv')).open() as fp:return [tuple(map(int,r.values())) for r in csv.DictReader(fp)]
for n,a,b in rows('census'):
    assert all(P(t) and P(2*n-t) and near(t,g) and near(2*n-t,g) for g,t in ((6,a),(12,b)))
    if n==770:print('770 homogeneous anchors',a,b)
for dm,nm,n,d,p,pp,q,qq,a,b,c,e,*fac in rows('phases'):
    assert (d%105,n%105)==(dm,nm) and pp==p+d and qq==q+d and p+qq==pp+q==2*n
    assert all(P(v) for v in (p,pp,q,qq,q+c,qq+e))
    assert all(not near(x,g) for x,g in ((q,6),(qq,6),(p,12),(pp,12)))
    assert all(1<h<v and v%h==0 for v,h in zip((p-6,p+6,pp-6,pp+6),fac))
    assert all(v%h for v in (p,p+a,pp,pp+b,q,q+c,qq,qq+e) for h in (3,5,7))
for n,k,h in rows('anchors'):
    cases=[(2*n-c,c) for c in range(2,2*n-1) if P(c) and P(2*n-c) and near(2*n-c,12)
           and not near(2*n-c,6) and not near(c,12)]
    assert len(cases)==k and sum(near(c,6) for b,c in cases)==h
    if n==770:print('770 eligible',cases)
