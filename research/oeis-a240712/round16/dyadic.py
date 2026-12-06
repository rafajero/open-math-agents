"""Read three exact int32 counts per index from moments.cpp (native byte order)."""
import numpy as np,sys,csv
from pathlib import Path
from math import gcd,isqrt
root=Path(__file__).parent
with (root.parent/'round15/diagonal.csv').open() as f:
 blocked={int(r['residue_mod_2310']) for r in csv.DictReader(f) if int(r['viable_of_27'])==0}
w=np.fromfile(sys.argv[1],dtype=np.int32).reshape(-1,3)
def isp(v):return v>=2 and all(v%i for i in range(2,isqrt(v)+1))
def brute(n,d,e,shifts):
    return sum(1 for k in shifts for x in range(2,2*n-k-1) if (y:=2*n-k-x)>=2 and all(isp(i) for i in (x,x+d,y,y+e)))
for n in [304,391,484,1201]:
 assert list(w[n])==[brute(n,6,6,(0,6,12)),brute(n,12,12,(0,12,24)),brute(n,6,12,(0,6,12,18))]
rows=[]
for X in (500,5000,50000,500000):
 ns=np.array([n for n in range(X+1,2*X+1) if n%2310 in blocked])
 weights=w[ns].sum(axis=1)
 s1=sum(map(int,weights));s2=sum(int(v)**2 for v in weights);d=len(ns)
 # Residue-specific Cauchy-Schwarz. Empty groups have zero guaranteed hits.
 saved=0
 for a in blocked:
  group=weights[ns%2310==a];u=sum(map(int,group));v=sum(int(z)**2 for z in group)
  if v:saved+=(u*u+v-1)//v
 rows.append((X,d,s1,s2,d-(s1*s1+s2-1)//s2,d-saved,int(np.count_nonzero(weights==0))))
with (root/'dyadic.csv').open('w',newline='') as f:
 out=csv.writer(f);out.writerow(['X','class_targets','S1','S2','bound','residue_bound','exact_failures']);out.writerows(rows)
print(rows)
