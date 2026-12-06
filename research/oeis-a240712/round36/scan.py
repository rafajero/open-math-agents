import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'round33'))
from window import sieve
p=sieve(203000)
starts=[b for b in range(2,1500) if p[b] and p[b+12]][:64]
for k in (16,32,64):
    counts=[0]*4
    for n in range(100001,101001):
        mixed=near=False
        for b in starts[:k]:
            x=2*n-b-12
            assert b+12<=x
            mixed |= any(p[t] and (p[t+6] or p[t-6]) for t in (x,x+12))
            near |= bool(p[x] and p[x+12])
        counts[2*bool(mixed)+bool(near)]+=1
    print(k,counts)
