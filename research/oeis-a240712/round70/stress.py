"""Segment both sides of T/2 in fresh, widely separated blocks."""
from math import isqrt
from bisect import bisect_left
from collections import Counter
import json
import numpy as np
from bands import sieve
def run(t0):
    half=t0//2
    width=1000000;lo=half-width;hi=half+width
    flags=np.ones(hi-lo+1,dtype=bool)
    for v in np.flatnonzero(sieve(isqrt(hi))):
        r=int(v);first=max(r*r,((lo+r-1)//r)*r)
        flags[first-lo::r]=False
    def p(x):
        assert lo<=x<=hi
        return bool(flags[x-lo])
    def typ(x,d,e):return p(x) and (p(x-d) or p(x+d)) and not p(x-e) and not p(x+e)
    cat=[q for q in range(half,hi-12) if typ(q,12,6)]
    bins=Counter();worst=(0,0,0,0)
    for t in range(t0,t0+2000,2):
        i=bisect_left(cat,(t+1)//2)
        for pos in range(i,len(cat)):
            q=cat[pos];x=t-q
            assert lo+12<=x and 4*q<=3*t
            if typ(x,6,12):
                rank=pos-i+1
                for cap in (32,128,295,512,1024):
                    if rank<=cap:bins[cap]+=1
                if rank>worst[0]:worst=(rank,t,x,q)
                break
        else:raise ValueError('segment exhausted')
    def tr(x):return x>1 and all(x%d for d in range(2,isqrt(x)+1))
    for x,g,h in ((worst[2],6,12),(worst[3],12,6)):
        assert tr(x) and any(tr(x+j) for j in (-g,g)) and not any(tr(x+j) for j in (-h,h))
    return {'counts':bins,'max':worst}
print(json.dumps({n:run(n) for n in (10**8,10**10,10**12)}))
