"""Compare two partial certificates on n=30301..30800; audit the shared exception."""
from pathlib import Path
from math import isqrt
import csv,sys
import numpy as np
D=Path(__file__).parent
x=np.arange(62000);P=x>=2;spf=x.copy()
for f in range(2,isqrt(len(x))+1):
 if P[f]:
  P[f*f::f]=False
  t=spf[f*f::f];np.minimum(t,f,out=t)
near=lambda g:np.roll(P,g)|np.roll(P,-g)
h6=near(6); right=np.flatnonzero(P&near(12))
def domain(n):
 q=right[np.searchsorted(right,(n+1)//2):np.searchsorted(right,3*n//2,'right')]
 return q,2*n-q
def capacities(q):
 live=set(map(int,q)); picked=set()
 for b in sorted(live):
  if b-12 not in picked:picked.add(b)
 return len(picked)
def critical(b,live):
 l=r=b
 while l-12 in live:l-=12
 while r+12 in live:r+=12
 return (b-l)%24==0 and (r-b)%24==0
def save(file,head,rows):
 with (D/(file+'.csv')).open('w') as f:
  w=csv.writer(f);w.writerow(head.split());w.writerows(rows)
def rough(v,z):return (spf[v]>z)|(spf[v]==v)
rows=[]
for n in range(30301,30801):
 q,p=domain(n);keep=rough(p,23);q=q[keep];p=p[keep]
 chosen=np.arange(len(q))%4!=3;k=int(P[p[chosen]].sum());C=capacities(q);gap=C-k+1
 # Same initial information; count individual additional primality tests.
 for policy in ('centers-first','neighbours-first'):
  live=set(map(int,q));cap=C;lo=k;cost=0;limit=max(64,3*gap)
  for action in (('c','v') if policy=='centers-first' else ('v','c')):
   if action=='c':
    for y in p[~chosen]:
     if lo>cap or cost>=limit:break
     cost+=1;lo+=int(P[y])
   else:
    for b in q:
     if lo>cap or cost>=limit:break
     b=int(b)
     if not critical(b,live):continue
     for y in (2*n-b-6,2*n-b+6):
      if cost>=limit:break
      if rough(y,13):
       cost+=1
       if P[y]:live.remove(b);cap-=1;break
  assert cap==capacities(live) and lo<=int(P[p].sum()) and cap>=capacities(q[~h6[p]])
  rows.append((32753+n-30301,n,policy,k,C,gap,limit,cost,lo,cap,int(lo>cap)))
save('tests','rodada n regra Kmin teto deficit limite custo Kfinal Cfinal certificado',rows)
for policy in ('centers-first','neighbours-first'):
 r=[v for v in rows if v[2]==policy];print(policy,sum(v[-1] for v in r),sum(v[7] for v in r))
# Revisit the failed target: allow deletions with zero immediate gain.
n=30529
q,p=domain(n);q=q[rough(p,23)];p=2*n-q
chosen=np.arange(len(q))%4!=3
K=int(P[p].sum());cost=int((~chosen).sum());live=set(map(int,q))
for b in q:
 if capacities(live)<K:break
 for y in (2*n-b-6,2*n-b+6):
  if rough(y,13):
   cost+=1
   if P[y]:live.remove(int(b));break
print('rescue',K,capacities(live),cost,'full capacity',capacities(q[~h6[p]]))
