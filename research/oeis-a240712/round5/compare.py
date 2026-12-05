"""Exact comparison of least lower endpoints for one vs four mixed bases."""
from math import isqrt
import numpy as np

limit = 10_000_000
prime = np.ones(2*limit+13, dtype=bool)
prime[:2] = False
for p in range(2,isqrt(len(prime)-1)+1):
    if prime[p]:
        prime[p*p::p] = False
six = prime[:-12] & prime[6:-6]
twelve = prime[:-12] & prime[12:]
candidates = np.flatnonzero((six | twelve)[:limit+1])
inf = 2*limit+1
least = np.full(limit+1, inf, dtype=np.int32)
for start in range(5,limit+1,250000):
    missing = np.arange(start,min(limit+1,start+250000))
    for a in candidates:
        if not len(missing) or a>missing[-1]:
            break
        i = missing.searchsorted(a)
        ns = missing[i:]
        b = 2*ns-a
        ok = (six[a] & twelve[b]) | (twelve[a] & six[b])
        least[ns[ok]] = a
        missing = np.concatenate((missing[:i],ns[~ok]))
assert (least[5:] < inf).all()
best = least.copy()
for j in (3,6,9):
    np.minimum(best[j:],least[:-j],out=best[j:])
for mask in (np.arange(5,limit+1),np.arange(8,limit+1,5)):
    print(len(mask),int((best[mask]<least[mask]).sum()))
    for arr in (least,best):
        i = mask[np.argmax(arr[mask])]
        print('maximum and first index:',int(arr[i]),int(i))
n=5614783
print('previous record:',[int(least[n-j]) for j in (0,3,6,9)])
