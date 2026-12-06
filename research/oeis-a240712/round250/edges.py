"""Only the first/last positions and the frequency are read per nonempty row and class."""
from pathlib import Path
import csv,json
import numpy as np
from math import isqrt
D=Path(__file__).parent
P=np.ones(602000,dtype=bool);P[:2]=False
for r in range(2,isqrt(len(P))+1):
 if P[r]:P[r*r::r]=False
def ep(d):return P&(np.roll(P,d)|np.roll(P,-d))
left=ep(6)&~ep(12);right=np.flatnonzero(ep(12)&~ep(6))
blocks=json.loads((D/'results.json').read_text())
stats=[]; audit=[]
for m in (1,5,15,30,60):
 lists=[np.flatnonzero(left[s::2*m])*(2*m)+s for s in range(2*m)]
 for R in blocks:
  n=R['start'];h=n+255
  q=right[(2*right>=n)&(2*right<=3*h)]
  A=np.maximum(n,(2*q+2)//3);B=np.minimum(h,2*q);cover=0;cap=0; guaranteed=set()
  for c in range(m):
   low=A+(c-A)%m;high=B-(B-c)%m;y=2*low-q;Y=2*high-q
   target=np.arange(n+(c-n)%m,h+1,m);must=np.zeros(len(target),dtype=bool);possible=np.zeros(len(target),dtype=int)
   degrees=[]
   for s in np.unique(y%(2*m)):
    i=np.flatnonzero((low<=high)&(y%(2*m)==s));L=lists[s];a=np.searchsorted(L,y[i]);b=np.searchsorted(L,Y[i],side='right');v=b>a
    if not np.any(v):continue
    a=a[v];b=b[v];Q=q[i[v]];d=b-a;degrees.extend(d)
    first=((Q+L[a])//2-target[0])//m;last=((Q+L[b-1])//2-target[0])//m
    must[first]=True;must[last]=True
    for t in range(len(target)):
     spans=(first<=t)&(t<=last)
     if np.any(spans&(last-first+1==d)):must[t]=True
     possible[t]+=np.count_nonzero(spans&((d>2)|(t==first)|(t==last)))
   guaranteed.update(map(int,target[must]));cover+=int(sum(must));ds=np.sort(degrees)[::-1]
   cap+=min(int(possible@(possible-1)),int(2*(np.arange(len(ds))@ds)))
  assert cover<=R['covered'] and cap>=R['F']
  stats.append([m,n,cover,cap])
  if m==60:
   for t in range(n,h+1):
    if t in guaranteed:continue
    witness=next((int(v) for v in R['selected'] if t<=2*v<=3*t and left[2*t-v]),0)
    if witness:audit.append([t,witness,2*t-witness])
 print(m,sum(t[2] for t in stats if t[0]==m),sum(t[3] for t in stats if t[0]==m),flush=True)
with (D/'edges.csv').open('w') as f:
 w=csv.writer(f);w.writerow(['mod','start','forced_coverage','collision_cap']);w.writerows(stats)

(D/'repairs.json').write_text(json.dumps(audit))
# Enrich the stage-two log with the independently obtained residue bounds.
log=D/'experiments.tsv'
with log.open() as f:ledger=list(csv.reader(f,delimiter='\t'))
for j,row in enumerate(blocks):
 m,n,c,F=stats[-len(blocks)+j]
 ledger[2+3*j][2]=f"Cota sem classes: {row['cap']}; com extremos módulo 60: {F}. F real: {row['F']}. Cobertura garantida: {c}/256."
with log.open('w') as f:csv.writer(f,delimiter='\t').writerows(ledger)
