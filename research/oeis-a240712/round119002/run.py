"""Frozen two-pass certificate and cost decomposition on n=96551..116550."""
from pathlib import Path
from math import isqrt
import csv,sys
import numpy as np
D=Path(__file__).parent
x=np.arange(2*116550+25);P=x>=2;spf=x.copy()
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
observations={}; lower={}
# Precompute integer weights on all complements. No primality label of a
# complement is used in the weights; only trial divisors up to sqrt(max) enter.
levels=(1,5,13,23)
top=3*116550//2
divisors=[d for d in range(2,isqrt(top)+1) if all(d%i for i in range(2,isqrt(d)+1))]
weights={}
for z in levels:
    weight=np.ones(top+1,dtype=np.int16)
    for d in divisors:
        if d>z:weight[d*d::d]-=1
    for d in divisors:
        if d<=z:weight[d*2::d]=0
    weights[z]=weight

def observe(n,q,live,known):
    # Diagnostic only. Queries and stopping conditions in both passes stay frozen.
    removed=[b for b in q if b not in live and P[2*n-b]]
    possible=sum(1 for b in q if P[2*n-b] and h6[2*n-b])
    # Greedy independent set in each residue class modulo six.
    def pack(sites):
        last={};size=0
        for b in sorted(sites):
            if b-last.get(b%6,-100)>=18:last[b%6]=b;size+=1
        return size
    c12=capacities(live);cjoint=pack(live)
    clean=[b for b in live if not (P[2*n-b-12] or P[2*n-b+12]) and not (h6[b] and h6[2*n-b])]
    cclean=pack(clean)
    K=sum(int(P[2*n-b]) for b in q)
    assert cclean<=cjoint<=c12
    w=int(removed[0]) if removed else 0
    anchors,centers=domain(n)
    scores=[int(weights[z][centers].sum()) for z in levels]
    assert all(score<=K for score in scores)
    lower[n]=(n,*scores,cclean,K)
    observations[n]=(n,known,K,c12,cjoint,cclean,len(removed),possible,w)
states={};rows=[];runs=[]
def bounds(n, live, rough):
    # Count marked live vertices; charge each incident live edge separately.
    marked={b for b in live if any((2*n-b)%f==0 for f in (29,31,37))}
    edges=sum((b-12 in live)+(b+12 in live) for b in marked)
    # A neighbour cannot survive if its anchor has a small divisor or its
    # reflected center fails cutoff 23, or it lies outside the window.
    def blocked(a):
        return not ((n+1)//2<=a<=3*n//2 and rough(a,23) and rough(2*n-a,23))
    modular=sum(blocked(b-12) and blocked(b+12) for b in marked)
    U=sum(b-12 not in live and b+12 not in live for b in marked)
    B=max(0,len(marked)-edges)
    assert B<=U and modular<=U
    return len(marked),edges,B,modular,U

controls=[]
boundrows=[];splits=[]
for n in controls+list(range(96551,116551)):
 q,p=domain(n);keep=rough(p,23);q=q[keep];p=p[keep]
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
  observe(n,q,live,lo)
  if lo<=cap:states[n]=live.copy()
  rows.append(((99003+n-96551 if n>=96551 else 0),n,policy,k,C,gap,limit,cost,lo,cap,int(lo>cap)))
save('tests','rodada n regra Kmin teto deficit limite custo Kfinal Cfinal certificado',rows)
for policy in ('critical',):
 r=[v for v in rows if v[2]==policy and v[1]>=96551];print(policy,sum(v[-1] for v in r),sum(v[7] for v in r))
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
  observe(n,q,live,K)
  states[n]=live.copy()
  audit.append((n,initial-K+1,limit-start,spent-start,spent-start-removed,removed-initial+cap,initial-cap,int(K>cap)))
 hybrid.append((rid,n,'hybrid',k,C,gap,limit,spent,K,cap,int(K>cap)))
save('tests','rodada n regra Kmin teto deficit limite custo Kfinal Cfinal certificado',[v for v in rows+hybrid])
print('hybrid',sum(v[-1] for v in hybrid if v[1]>=96551),sum(v[7] for v in hybrid if v[1]>=96551))

save('audit','n deficit budget used negative neutral gain ok',audit)
print("second-pass targets",sum(n>=96551 for n,*_ in audit))

save('runs','n L1 L2 L3 L4',runs)


refined=[];checks=[];summary=[];components=[]
for rid,n,_,k,C,gap,limit,spent,K,cap,ok in hybrid:
 if not ok:
  live=states[n]
  assert capacities(live)==cap
  boundrows.append((n,cap-K+1,*bounds(n,live,rough)))
  L=sum(bool(P[2*n-b]) for b in live)
  trueK=sum(bool(P[y]) for y in domain(n)[1]);assert K==trueK
  R=K-L
  _,_,M,I,B,_,U=boundrows[-1]
  Q=cap-L-U
  assert (M-I>=cap-K+1)==(R>=Q+U-M+I+1)
  violations=sum(b+12 in live and P[2*n-b] and P[2*n-b-12] for b in live)
  splits.append((n,K,cap,L,R,U,Q,U-M+I,int(violations)))
  singles={b for b in live if b-12 not in live and b+12 not in live}
  counts=[sum(any((2*n-b)%f==0 for f in (29,31,37) if f<=z) for b in singles) for z in (29,31,37)]
  total_gain=0
  for a in sorted(b for b in live if b-12 not in live):
   path=[a]
   while path[-1]+12 in live:path.append(path[-1]+12)
   deleted=[i+1 for i,b in enumerate(path) if any((2*n-b)%f==0 for f in (29,31,37))]
   gain=(len(path)+1)//2-capacities([b for i,b in enumerate(path,1) if i not in deleted])
   if gain:components.append((n,a,len(path),str(deleted),gain))
   total_gain+=gain
  summary.append((n,cap-K+1,*counts,total_gain,spent,limit))
  # Enumerate multiples in the reflected interval; only hits need a factor witness.
  start=cap;hits=0;probes=0;cost_to_cert=None
  low=2*n-max(live);high=2*n-min(live)
  for f in (29,31,37):
   for y in range(((low+f-1)//f)*f,high+1,f):
    probes+=1;b=2*n-y
    if b not in live or y==f:continue
    assert y%f==0
    hits+=1;live.remove(b);cap=capacities(live)
    checks.append((n,f,y,b,cap))
    if cap<K and cost_to_cert is None:cost_to_cert=(hits,probes,cap)
  print('refinement',n,K,start,spent,limit,cost_to_cert,'full',cap,hits,probes)
 refined.append((rid,n,'cut37',k,C,gap,limit,spent,K,cap,int(K>cap)))
save('tests','rodada n regra Kmin teto deficit limite custo Kfinal Cfinal certificado',[v for v in rows+hybrid+refined if v[1]>=96551])
save('checks','n factor composite vertex capacity',checks)


save('summary','n deficit U29 U31 U37 gain used budget',summary)
save('components','n start length positions gain',components)
print(summary)

save('bounds','n deficit marked incidence B modular U',boundrows)
# Membership control: two neighbouring Goldbach partitions of the same sum.
homogeneous=[]
for n in controls+list(range(96551,116551)):
    for b in range(3,n-5,2):
        if P[b] and P[b+6] and P[2*n-b] and P[2*n-b-6]:
            homogeneous.append((n,b,2*n-b,b+6,2*n-b-6))
            break
save('homogeneous','n p q p_plus6 q_minus6',homogeneous)

save('splits','n K C live_hits removed_hits U remaining_slack double_incidence collisions',splits)

save('mixed','n known K C12 Cjoint Cclean R removable witness',list(observations.values()))

save('lower','n B1 B5 B13 B23 J K',list(lower.values()))
# Apply the lower bound on shorter complement windows as a separate diagnostic.
windows=[]
for n,*scores,J,K in lower.values():
    _,p=domain(n)
    window=[int(weights[23][p[p<=c]].sum()) for c in (n,5*n//4)]
    windows.append((n,*window,J))
save('windows','n half three_quarters J',windows)
