"""Coverage at every eligible total in the stated interval; verify both ordered partitions."""
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'round33'))
from window import sieve
p=sieve(2000020)
groups=Counter()
first_miss={}
for t in range(630,2000001,30):
    k=next(r for r in (7,11,13,17,19,23) if t%r)
    found=[]
    for d in (6,12):
        witness=None
        for x in range(2,k*k-d):
            q=t-x-d
            if x+d>q or q<=k-1:
                continue
            if p[q] and p[q+d]:
                assert p[x] and p[x+d] and x+(q+d)==(x+d)+q==t
                witness=(x,q)
                break
        found.append(witness)
    group=bool(found[0])+2*bool(found[1])
    groups[k,group]+=1
    if not group:first_miss.setdefault(k,t)
for k in sorted({k for k,g in groups}):
    print(k,*[groups[k,g] for g in range(4)],first_miss.get(k))
print('total',sum(groups.values()),'successful',sum(c for (k,g),c in groups.items() if g))
