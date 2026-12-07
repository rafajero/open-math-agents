"""Reproduce the R12750 ledger with NumPy, using exact integer arithmetic."""
from itertools import product
from math import isqrt
from pathlib import Path
import csv
import numpy as np
D=Path(__file__).parent
signs=list(product((-6,6),(-6,6),(-12,12),(-12,12)))
def forms(p,q,d,s):
 a,b,c,e=s
 return [p,p+d,q,q+d,p+a,p+d+b,q+c,q+d+e]
def ok(r,d,n,s):
 return any(all(v%r for v in forms(p,2*n-d-p,d,s)) for p in range(r))
masks={(r,d,n):{s for s in signs if ok(r,d,n,s)} for r in [3,5,7] for d in range(r) for n in range(r)}
x=np.arange(300000);P=x>=2
for r in range(2,isqrt(len(P))+1):
 if P[r]:P[r*r::r]=False
S=x>=2
for r in np.flatnonzero(P[:62]): S &= (x==r)|(x%r!=0)
def endpoints(g):return P&(np.roll(P,g)|np.roll(P,-g))
L=endpoints(6)&~endpoints(12);R=endpoints(12)&~endpoints(6)
rows=[]
for u,v in product(range(105),repeat=2):
 ss=set.intersection(*(masks[r,u%r,v%r] for r in (3,5,7)))
 if len(ss)!=1:continue
 s=ss.pop();d=next(j for j in range(1002,1212,2) if j%105==u)
 residues=np.array([p for p in range(210) if all(all(z%r for z in forms(p,2*v-d-p,d,s)) for r in (2,3,5,7))])
 anchors=np.flatnonzero(R[:-d]&R[d:])
 for base in (10000,100000):
  for i in range(250):
   n=base+(v-base)%105+105*i
   lo=(n+1)//2;hi=3*n//2-d
   p=(210*np.arange(lo//210,hi//210+1)[:,None]+residues).ravel()
   p=p[(p>=lo)&(p<=hi)];q=2*n-d-p
   z=forms(p,q,d,s)
   rough=np.logical_and.reduce([S[t] for t in z])
   centers=rough&np.logical_and.reduce([P[t] for t in z[:4]])
   forced=centers&np.logical_and.reduce([P[t] for t in z[4:]])
   exact=forced&L[p]&L[p+d]&R[q]&R[q+d]
   a=anchors[np.searchsorted(anchors,lo):np.searchsorted(anchors,hi,'right')]
   b=2*n-d-a
   counts=[int(k.sum()) for k in [rough,centers,forced,exact]]
   assert counts[-1]==int((L[b]&L[b+d]).sum())
   rows.append([2751+len(rows),base,d,n,*s,*counts])
assert len(rows)==10000 and len({(r[2],r[3]) for r in rows})==10000
with (D/'tests.csv').open('w') as f:
 w=csv.writer(f);w.writerow('rodada escala d n a b c e crivo centros vizinhos exato'.split());w.writerows(rows)
for base in [10000,100000]:
 t=np.array([r[-4:] for r in rows if r[1]==base]);print(base,t.sum(axis=0),(t>0).sum(axis=0))
