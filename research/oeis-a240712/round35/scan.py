"""Check the reverse five-position test against endpoint enumeration."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'round33'))
from window import sieve
p=sieve(203000)
starts=[b for b in range(2,1500) if p[b] and p[b+12]][:64]
counts=[0,0,0]
for n in range(100001,101001):
    hits=[]
    for b in starts:
        u=2*n-b-18
        edges=[p[u+6*j] and p[u+6*j+6] for j in range(4)]
        direct=any(p[x] and (p[x-6] or p[x+6]) for x in (2*n-b,2*n-b-12))
        assert direct==any(edges)
        hits.append(direct)
    for i,k in enumerate((16,32,64)):
        counts[i]+=any(hits[:k])
print(counts)
