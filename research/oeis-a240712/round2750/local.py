"""All signed directions for both representations, CRT phase table."""
from itertools import product
from collections import Counter
from pathlib import Path
import csv
D=Path(__file__).parent
signs=list(product((-6,6),(-6,6),(-12,12),(-12,12)))
table={}
for r in (3,5,7):
 for d in range(r):
  for n in range(r):
   mask=0
   for i,(a,b,c,e) in enumerate(signs):
    for p in range(r):
     q=2*n-p-d
     if all(v%r for v in (p,p+a,p+d,p+d+b,q,q+c,q+d,q+d+e)):
      mask|=1<<i;break
   table[r,d,n]=mask
counts=Counter();seen=set();least=(17,None)
with (D/'phases.csv').open('w') as f:
 w=csv.writer(f);w.writerow(['d_mod105','n_mod105','admissible_signs'])
 for d in range(105):
  for n in range(105):
   mask=65535
   for r in (3,5,7):mask &= table[r,d%r,n%r]
   k=mask.bit_count();w.writerow([d,n,k]);counts[k]+=1
   if not k:seen.add((d,n))
   elif k<least[0]:least=(k,(d,n))
expected={(d,n) for d in range(105) for n in range(105) if d%3 and n%3}
print('phase histogram',dict(counts),'extra holes',len(seen-expected),'missed mod3 bans',len(expected-seen),'min positive',least)
