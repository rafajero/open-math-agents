"""Frozen two-pass certificate and cost decomposition on n=33551..34550 plus historical control."""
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
rows=[];runs=[]
for n in [33259,*range(33551,34551)]:
 q,p=domain(n);keep=rough(p,23);q=q[keep];p=p[keep]
 S=set(map(int,q));lens=[sum(all(b+12*i in S for i in range(j+1)) for j in range(5)) for b in S if b-12 not in S];assert max(lens)<=4
 runs.append((n,*[lens.count(j) for j in range(1,5)]))
 chosen=np.arange(len(q))%4!=3;k=int(P[p[chosen]].sum());C=capacities(q);gap=C-k+1
 # Same initial information; count individual additional primality tests.
 for policy in ('critical',):
  live=set(map(int,q));cap=C;lo=k;cost=0;limit=max(64,3*gap)
  for action in ('c','v'):
   if action=='c':
    for y in p[~chosen]:
     if lo>cap or cost>=limit:break
     cost+=1;lo+=int(P[y])
   else:
    for b in q:
     if lo>cap or cost>=limit:break
     b=int(b)
     gain=critical(b,live)
     if policy=="critical" and not gain:continue
     for y in (2*n-b-6,2*n-b+6):
      if cost>=limit:break
      if rough(y,13):
       cost+=1
       if P[y]:live.remove(b);cap-=int(gain);break
  assert cap==capacities(live) and lo<=int(P[p].sum()) and cap>=capacities(q[~h6[p]])
  rows.append((36003+n-33551,n,policy,k,C,gap,limit,cost,lo,cap,int(lo>cap)))
save('tests','rodada n regra Kmin teto deficit limite custo Kfinal Cfinal certificado',rows)
for policy in ('critical',):
 r=[v for v in rows if v[2]==policy and v[1]!=33259];print(policy,sum(v[-1] for v in r),sum(v[7] for v in r))
# Frozen continuation; critical phase skipped these vertices without querying them.
hybrid=[];audit=[];events=[]
for row in rows:
 if row[2]!='critical':continue
 rid,n,_,k,C,gap,limit,spent,K,cap,ok=row
 if not ok and spent<limit:
  q,p=domain(n);q=q[rough(p,23)];live=set(map(int,q));deferred=[]
  for b in map(int,q):
   if not critical(b,live):deferred.append(b);continue
   if any(rough(y,13) and P[y] for y in (2*n-b-6,2*n-b+6)):live.remove(b)
  assert capacities(live)==cap and spent<limit
  root={}
  for b in sorted(live):root[b]=root.get(b-12,b)
  start=spent;initial=cap;removed=0
  for b in deferred:
   if K>cap or spent>=limit:break
   for y in (2*n-b-6,2*n-b+6):
    if spent>=limit:break
    if rough(y,13):
     spent+=1
     before=cap
     if P[y]:live.remove(b);removed+=1;cap=capacities(live)
     events.append((n,spent-start,root[b],b,y,int(P[y]),before-cap))
     if P[y]:break
  audit.append((n,initial-K+1,limit-start,spent-start,spent-start-removed,removed-initial+cap,initial-cap,int(K>cap)))
 hybrid.append((rid,n,'hybrid',k,C,gap,limit,spent,K,cap,int(K>cap)))
save('tests','rodada n regra Kmin teto deficit limite custo Kfinal Cfinal certificado',[v for v in rows+hybrid if v[1]!=33259])
print('hybrid',sum(v[-1] for v in hybrid if v[1]!=33259),sum(v[7] for v in hybrid if v[1]!=33259))

save('audit','n deficit budget used negative neutral gain ok',audit)
print(audit)

save('runs','n L1 L2 L3 L4',runs)

save('events','n query root site neighbour prime gain',events)
intervals=[]
for n in sorted(set(e[0] for e in events)):
 block=[];idx=0
 for e in (v for v in events if v[0]==n):
  block.append(e)
  if e[-1]:
   idx+=1
   roots={v[2] for v in block};positive={v[2] for v in block if v[-2]}
   neutral={v[2] for v in block if v[-2] and not v[-1]}
   intervals.append((n,idx,len(block),len(roots),len(roots-positive),len(neutral)))
   block=[]
 if block:
  roots={v[2] for v in block};positive={v[2] for v in block if v[-2]};neutral={v[2] for v in block if v[-2] and not v[-1]};intervals.append((n,0,len(block),len(roots),len(roots-positive),len(neutral)))
save('intervals','n drop queries roots negative_only neutral',intervals)
n=34274
q,p=domain(n)
for cutoff in (23,29,31,37):
 keep=rough(p,cutoff)
 print('exhaustive',cutoff,int(P[p].sum()),capacities(q[keep & ~h6[p]]))
