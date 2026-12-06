"""Compute the factorial moment from pairs of equal differences, independently of the row sums."""
from math import isqrt
from itertools import combinations
import csv
from pathlib import Path
D=Path(__file__).parent
def prime(x):return x>=2 and all(x%d for d in range(2,isqrt(x)+1))
def typ(x,d,e):return prime(x) and any(prime(x+j) for j in (-d,d)) and not any(prime(x+j) for j in (-e,e))
rows=list(csv.DictReader((D/'counts.csv').open()))
for lo in (301,557):
 hi=lo+255
 s=set(x for x in range(2,3*hi//2+1) if typ(x,6,12))
 t=[x for x in range(2,3*hi//2+1) if typ(x,12,6)]
 collisions=0
 for q,Q in combinations(t,2):
  d=Q-q
  for p in s:
   T=p+q
   if T%2 or not 2*lo<=T<=2*hi or p-d not in s:continue
   if 4*q>=T and 4*Q<=3*T:collisions+=2
 vals=[int(r['lower12'])+int(r['upper12']) for r in rows if lo<=int(r['n'])<=hi]
 assert sum(v*(v-1) for v in vals)==collisions
 print(lo,collisions)
