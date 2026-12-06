"""Independent arithmetic-progression prefix sums; no masks or per-index counts."""
import csv,json
from pathlib import Path
import numpy as np
from math import isqrt
D=Path(__file__).parent
blocks=json.loads((D/'results.json').read_text())
P=np.ones(602000,dtype=bool);P[:2]=False
for r in range(2,isqrt(len(P))+1):
 if P[r]:P[r*r::r]=False
def ep(d):return P&(np.roll(P,d)|np.roll(P,-d))
left=ep(6)&~ep(12);qs=np.flatnonzero(ep(12)&~ep(6))
out=[]
for m in (1,5,15,30,60):
 prefs=[np.r_[0,np.cumsum(left[s::2*m])] for s in range(2*m)]
 for row in blocks:
  n=row['start'];h=n+255
  q=qs[(2*qs>=n)&(2*qs<=3*h)]
  A=np.maximum(n,(2*q+2)//3);B=np.minimum(h,2*q)
  S=F=cover=0
  for c in range(m):
   lo=A+(c-A)%m;hi=B-(B-c)%m
   y=2*lo-q;Y=2*hi-q
   d=np.zeros(len(q),dtype=int)
   for s in np.unique(y%(2*m)):
    ii=(lo<=hi)&(y%(2*m)==s)
    d[ii]=prefs[s][Y[ii]//(2*m)+1]-prefs[s][y[ii]//(2*m)]
   d=np.sort(d)[::-1]
   S+=int(sum(d));F+=int(2*(np.arange(len(d))@d));cover+=int(max(d))
  assert S==row['S'] and F>=row['F'] and cover<=row['covered']
  out.append([m,n,S,F,cover])
 print(m,sum(r[3] for r in out if r[0]==m),sum(r[4] for r in out if r[0]==m),flush=True)
with (D/'strata.csv').open('w') as f:
 w=csv.writer(f);w.writerow(['mod','start','first','collision_cap','guaranteed_covered']);w.writerows(out)
