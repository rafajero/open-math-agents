"""Interior candidate ranks. Fix the rule before comparing the two ranges."""
from pathlib import Path
from bisect import bisect_left
from collections import Counter
import csv,json
from bands import sieve
D=Path(__file__).parent
p=sieve(2201000)
def ep(x,d):return x>=2 and p[x] and (p[x+d] or (x>=d and p[x-d]))
def only(x,d,e):return ep(x,d) and not ep(x,e)
def run():
    catalogue=[q for q in range(19,1700000) if only(q,12,6)]
    with (D/'orient.csv').open() as f:
        misses={int(r['T']) for r in csv.DictReader(f) if r['mode']=='5' and r['first_lower']=='0'}
    out={}
    for start in (200002,2100002):
        hits=Counter();worst=(0,0,0,0);direction=Counter();bad=0
        for t in range(start,start+20000,2):
            j=bisect_left(catalogue,(t+1)//2)
            for rank in range(1,len(catalogue)-j+1):
                q=catalogue[j+rank-1]
                if 4*q>3*t:
                    bad+=1;break
                x=t-q
                if only(x,6,12):
                    assert x+q==t and t<=2*q and 4*q<=3*t
                    for lim in (8,32,128,512):
                        if rank<=lim:hits[lim]+=1
                    if t in misses:hits['recovered']+=1
                    direction['plus' if p[q+12] else 'minus']+=1
                    if rank>worst[0]:worst=(rank,t,x,q)
                    break
        out[start]=dict(hits=hits,worst=worst,no_pair=bad,direction=direction)
    return out
if __name__=='__main__':print(json.dumps(run()))
