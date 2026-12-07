"""Run diagnose first, then old, then holdout. Reads the ten prior deficits."""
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
if sys.argv[1]=='diagnose':
 rows=[]
 for t in csv.DictReader((D.parent/'round32751/targets.csv').open()):
  n,k,c=map(int,[t['n'],t['K'],t['refinado']])
  if k>c:continue
  q,p=domain(n);v=~h6[p]&rough(p,13);live=set(map(int,q[v]))
  assert capacities(live)==c
  steps=0
  for fac,b in sorted((int(spf[y]),int(b)) for b,y in zip(q[v],p[v]) if not P[y]):
   before=critical(b,live);live.remove(b);c-=int(before);steps+=1
   rows.append((n,k,steps,fac,b,2*n-b,int(before),c))
   assert capacities(live)==c
   if k>c:break
 save('deletions','n K passo fator q p ganho teto',rows)
 for n in sorted(set(r[0] for r in rows)):print([r for r in rows if r[0]==n][-1])
 sys.exit()
z=int(sys.argv[2]);budget=int(sys.argv[3]);rs=[]
for n in (range(301,20301) if sys.argv[1]=='old' else range(20301,30301)):
 q,p=domain(n);K=int(P[p].sum());base=capacities(q[~h6[p]&rough(p,13)])
 sel=rough(p,z);qq=q[sel];pp=p[sel];kmin=int(P[pp[np.arange(len(pp))%4!=3]].sum())
 u=set(map(int,qq));cap=capacities(u);initial=cap;checks=0
 eligible=qq[rough(pp-6,13)|rough(pp+6,13)]
 for b in eligible:
  if checks==budget:break
  b=int(b)
  if not critical(b,u):continue
  checks+=1
  if h6[2*n-b]:u.remove(b);cap-=1
 truth=capacities(q[~h6[p]&sel])
 assert cap==capacities(u) and kmin<=K and truth<=cap
 rs.append((n,K,kmin,base,truth,initial,cap,checks,len(pp)))
save(sys.argv[1],'n K Kmin base exato inicial parcial consultas candidatos',rs)
print(len(rs),[sum(r[a]>r[b] for r in rs) for a,b in [(1,3),(1,4),(1,5),(1,6),(2,5),(2,6)]],sum(r[7] for r in rs))
