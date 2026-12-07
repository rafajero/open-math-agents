from functools import cache
from math import isqrt
from collections import Counter
import csv
from pathlib import Path
D=Path(__file__).parent
@cache
def prime(x):
    return x>=2 and all(x%i for i in range(2,isqrt(x)+1))
def inspect(n):
    anchors=[b for b in range((n+1)//2,3*n//2+1) if prime(b) and (prime(b-12) or prime(b+12))]
    K=sum(prime(2*n-b) for b in anchors)
    live={b for b in anchors if all((2*n-b)%p for p in (2,3,5,7,11,13,17,19,23)) and not (prime(2*n-b-6) or prime(2*n-b+6))}
    def cap(s):
        chosen=set()
        for b in sorted(s):
            if b-12 not in chosen:chosen.add(b)
        return len(chosen)
    alone={b for b in live if not ({b-12,b+12}&live)}
    u=[sum(any((2*n-b)%p==0 for p in factors) for b in alone) for factors in [(29,), (29,31), (29,31,37)]]
    return [cap(live)-K+1,*u,cap(live)-cap({b for b in live if all((2*n-b)%p for p in (29,31,37))})]
if __name__=='__main__':
    for r in csv.DictReader((D/'summary.csv').open()):
        assert inspect(int(r['n']))==[int(r[k]) for k in ('deficit','U29','U31','U37','gain')],r
