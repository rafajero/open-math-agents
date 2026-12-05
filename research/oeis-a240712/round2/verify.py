"""Test actual ordered A240713 pairs, then propagate their witnesses to A240712."""
from math import isqrt
import numpy as np

N = 1_000_000
M = N + 6
prime = np.ones(2*M + 13, dtype=bool)
prime[:2] = False
for p in range(2, isqrt(len(prime)-1)+1):
    if prime[p]:
        prime[p*p::p] = False

def witnesses(d):
    # The ordered pairs at m are (x,y+d) and (x+d,y), with x+d <= y.
    smaller = prime[:-d] & prime[d:]
    ans = np.zeros(M+1, dtype=int)
    missing = np.arange(1, M+1)
    for x in np.flatnonzero(smaller[:M+1]):
        k = missing.searchsorted(x+d)
        m = missing[k:]
        good = smaller[2*m-d-x]
        ans[m[good]] = x
        missing = np.concatenate((missing[:k], m[~good]))
    return ans

ws = {d: witnesses(d) for d in (6,12)}
ns = np.arange(5, N+1)
seen = np.zeros(len(ns), dtype=bool)
for d, w in ws.items():
    hit = np.zeros(len(ns), dtype=bool)
    for offset in (-d//2, 0, d//2):
        m = ns + offset
        hit |= (m >= 0) & (w[np.maximum(0,m)] > 0)
    print(d, "misses after propagation:", ns[~hit].tolist())
    seen |= hit
direct = (ws[6][ns] != 0) | (ws[12][ns] != 0)
print("combined misses:", ns[~seen].tolist())
print("rescued:", ns[seen & ~direct].tolist())
for n in ns[seen & ~direct]:
    for d, w in ws.items():
        for m in (n-d//2, n+d//2):
            if m >= 0 and (x := w[m]):
                y = 2*m-d-x
                print(n,m,d,x,y)
                break
        else:
            continue
        break
