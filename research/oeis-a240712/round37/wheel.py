"""Four required forms and four forbidden neighbours at a fixed target residue."""
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path
import csv
from numpy import arange, gcd, bitwise_or, unique
primes=(5,7,11,13)
W=prod(primes)
def masks(r,c):
    ans=set()
    for x in range(r):
        q=c-x
        if all(y%r for y in (x,x+6,q,q+12)):
            ans.add(sum(1<<i for i,y in enumerate((x-12,x+12,q-6,q+6)) if y%r==0))
    return ans

def run():
    local={r:[masks(r,c) for c in range(r)] for r in primes}
    histogram=Counter()
    x=arange(W)
    with Path(__file__).with_name('residues.csv').open('w',newline='') as f:
        out=csv.writer(f);out.writerow(['T_mod_5005','max_blocked','attainable_masks'])
        for c in range(W):
            possible={0}
            for r in primes:
                possible={s|m for s,m in product(possible,local[r][c%r])}
            q=c-x
            keep=(gcd(x,W)==1)&(gcd(x+6,W)==1)&(gcd(q,W)==1)&(gcd(q+12,W)==1)
            flags=bitwise_or.reduce([(gcd(v,W)>1)*(1<<i) for i,v in enumerate((x-12,x+12,q-6,q+6))])
            assert set(unique(flags[keep]))==possible
            maximum=max(s.bit_count() for s in possible)
            histogram[maximum]+=1
            out.writerow([c,maximum,' '.join(map(str,sorted(possible)))])
            if c in (0,W-12):
                print('phase',c,'masks',sorted(possible))
    print('histogram',sorted(histogram.items()))
if __name__=='__main__':run()
