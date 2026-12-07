"""Classify cutoff-61 survivors independently of the forward sieve in R12750."""
from pathlib import Path
from math import isqrt
import csv
import numpy as np

root = Path(__file__).resolve().parent
limit = 260000
# Store least prime factor for every integer, including primes themselves.
spf = np.arange(limit)
for prime in range(2, isqrt(limit - 1) + 1):
    if spf[prime] == prime:
        multiples = spf[prime * prime::prime]
        untouched = multiples == np.arange(prime * prime, limit, prime)
        multiples[untouched] = prime
idx = np.arange(limit)
prime = (spf == idx) & (idx >= 2)
rough = (spf > 61) | prime
rows = []
cache = {}
with (root.parent / 'round12750' / 'tests.csv').open() as f:
    for row in csv.DictReader(f):
        old, scale, d, n, a, b, c, e, total, centers, forced, exact = map(int,row.values())
        key = (d,a,b,c,e)
        if key not in cache:
            points = np.arange(20,limit-d-20)
            def endpoint(offset, side):
                other = 12 if side == 6 else 6
                center_ok = prime[points] & prime[points+d]
                i,j = offset
                neigh_ok = prime[points+i] & prime[points+d+j]
                keep = rough[points] & rough[points+d] & rough[points+i] & rough[points+d+j]
                exclusive = ~(prime[points-other] | prime[points+other] |
                              prime[points+d-other] | prime[points+d+other])
                flags = np.zeros(limit,dtype=np.uint8)
                flags[points] = keep * (1 + 2*center_ok + 4*neigh_ok + 8*exclusive)
                return flags
            left = endpoint((a,b),6)
            right = endpoint((c,e),12)
            cache[key] = np.flatnonzero(left),left,right
        points,left,right = cache[key]
        lo, hi = (n+1)//2, 3*n//2-d
        p = points[np.searchsorted(points,lo):np.searchsorted(points,hi,'right')]
        flags = left[p] & right[2*n-d-p]
        flags = flags[flags%2==1]
        hist = np.bincount(((flags>>1)&3),minlength=4)
        both, only_neighbours, only_centers, neither = map(int,hist)
        assert (len(flags),only_neighbours+neither,neither,int((flags==15).sum())) == (total,centers,forced,exact)
        marginal_cap = neither + min(only_centers,only_neighbours)
        rows.append((old+10000,old,scale,d,n,both,only_centers,only_neighbours,neither,exact,marginal_cap))
assert len(rows)==len(set(r[0] for r in rows))==10000
with (root/'overlap.csv').open('w') as f:
    w=csv.writer(f); w.writerow('rodada origem escala d n ambos so_centros so_vizinhos nenhum exato teto'.split()); w.writerows(rows)
for scale in (10000,100000):
    vals=np.array([r[5:] for r in rows if r[2]==scale])
    print(scale,vals.sum(axis=0).tolist())
