"""Count unordered A240713 edge pairs by the smaller of their two lower endpoints."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from runpy import run_path
import csv
import numpy as np
root=Path(__file__).resolve().parent
with redirect_stdout(StringIO()): data=run_path(str(root.parent/'round2/verify.py'))
prime=data['prime']
def centers(n,d):
    return [(x,2*n-d-x) for x in range(2,n-d+1) if all(prime[t] for t in (x,x+d,2*n-d-x,2*n-x))]
def diagonal(n):
    return sum(all(prime[n-r-s+v] for v in (0,2*g,2*r,2*r+2*g)) for g in (3,6) for r in range(g) for s in (0,g,2*g))
def mixed(n):
    return [(x,y,j) for j in range(4) for x in range(2,2*n-6*j-1) if (y:=2*n-6*j-x)>=2 and all(prime[v] for v in (x,x+6,y,y+12))]
miss=[m for m in range(5,1000001) if not data['ws'][6][m]]
affected=sorted({m+h for m in miss for h in (-3,0,3) if 300<m+h<=1000000})
rows=[]
for n in affected:
    c=[len(centers(n+h,6)) for h in (-3,0,3)]
    rows.append([n,*c,sum(c),sum(len(centers(n+h,12)) for h in (-6,0,6)),diagonal(n),len(mixed(n))])
with (root/'fragile.csv').open('w',newline='') as f:
    w=csv.writer(f);w.writerow(['n','left6','center6','right6','sum6','sum12','diagonal_rows','mixed_x_y_j']);w.writerows(rows)
m=min(r[4] for r in rows)
print('misses, affected, min, minimizers:',len(miss),len(rows),m,[r for r in rows if r[4]==m])
print('positive counts for 12, diagonal, mixed:',[sum(r[c]>0 for r in rows) for c in (5,6,7)])
for n,*_ in [r for r in rows if r[4]==m]:
 print(n,'centers',[(n+h,centers(n+h,6)) for h in (-3,0,3)],'first mixed',mixed(n)[0])
