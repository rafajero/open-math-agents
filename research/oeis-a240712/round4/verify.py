"""Exact Eratosthenes sieve for 2n=x+y, x,x+6,y,y+12 prime (roles orientable)."""
from math import isqrt
import numpy as np

LIMIT = 10_000_000
prime = np.ones(2*LIMIT+13, dtype=bool)
prime[:2] = False
for p in range(2,isqrt(len(prime)-1)+1):
    if prime[p]:
        prime[p*p::p] = False
six = prime[:-12] & prime[6:-6]
twelve = prime[:-12] & prime[12:]
candidates = np.flatnonzero((six | twelve)[:LIMIT+1])
holes = []
record = (0,0,0,0)
for start in range(5,LIMIT+1,250_000):
    stop = min(LIMIT+1,start+250_000)
    missing = np.arange(start,stop)
    for a in candidates:
        if not len(missing) or a > missing[-1]:
            break
        i = missing.searchsorted(a)
        ns = missing[i:]
        bs = 2*ns-a
        ab = six[a] & twelve[bs]
        ba = twelve[a] & six[bs]
        ok = ab | ba
        if a > record[0] and ok.any():
            j = np.argmax(ok)
            x,y = (a,bs[j]) if ab[j] else (bs[j],a)
            record = (int(a),int(ns[j]),int(x),int(y))
        missing = np.concatenate((missing[:i],ns[~ok]))
    holes.extend(map(int, missing))
print('Number of misses:',len(holes),'First misses:',holes[:30])
print('Largest least summand, index and oriented pair:',record)
for n in (5,6,7,16,34,76,229):
    x = next(x for x in range(2,2*n) if six[x] and twelve[2*n-x])
    print(n,x,2*n-x)
