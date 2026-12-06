"""Recheck the nine extremal cycles using gcd directly, including their endpoints."""
from ast import literal_eval
from itertools import combinations
from math import gcd
from pathlib import Path
from shapes import shapes
root=Path(__file__).parent
patterns=[(0,30,90,3,3,0),(0,60,90,3,0,0),(0,42,90,2,0,1),(0,48,90,2,3,1),
          (0,24,60,0,1,0),(0,36,60,3,2,3),(0,24,66,0,3,1),(0,42,66,2,0,3)]
assert list(shapes())==patterns[:2]
assert set(patterns)<=set(shapes(False))
distances=sorted({abs(a-b+l) for s in patterns
                  for coords,h in [(s[:3],6),([x+6*j for x,j in zip(s,s[3:])],12)]
                  for a,b in combinations(coords,2) for l in (-h,0,h)})
line=next(l for l in (root/'Certificates.lean').read_text().splitlines() if l.startswith('def distances'))
assert literal_eval(line.split(':=')[1].strip())==distances
def passes(p,n,x,s):
    for u,j in zip(s,s[3:]):
        z=x+u;y=2*n-z-6*j
        if any(gcd(v,p)!=1 for v in (z,z+6,y,y+12)):return False
    return True
for row in (root/'maxima.txt').read_text().splitlines():
    p,mode,g,n,x=map(int,row.split())
    ss=patterns[:(1,2,8)[mode]]
    starts=[t for t in range(x,x+g+1) if any(passes(p,n,t,s) for s in ss)]
    assert starts==[x,x+g],(row,starts)
print('Verified shape classification, slot-distance list and all nine extremal intervals.')
