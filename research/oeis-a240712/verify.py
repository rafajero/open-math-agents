"""Exact witness search for B+B, B = lower endpoints of prime pairs at gap 6."""
from math import isqrt
import numpy as np

limit = 1_000_000
prime = np.ones(2 * limit + 7, dtype=bool)
prime[:2] = False
for divisor in range(2, isqrt(len(prime) - 1) + 1):
    if prime[divisor]:
        prime[divisor**2::divisor] = False
lower = prime[:-6] & prime[6:]
missing = np.arange(1, limit + 1)
# The smaller endpoint of an unordered decomposition is at most n.
for p in np.flatnonzero(lower[:limit + 1]):
    index = missing.searchsorted(p)
    active = missing[index:]
    missing = np.concatenate((missing[:index], active[~lower[2 * active - p]]))
holes = set(map(int, missing))
print("Missing n >= 5 for 2*n in B+B:", sorted(n for n in holes if n >= 5))
bad = [n for n in range(5, limit + 1) if all(k <= 0 or k in holes for k in (n,n-3,n-6))]
print("Missing n >= 5 after translations:", bad)
