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
    screened=sorted(b for b in anchors if all((2*n-b)%p for p in (2,3,5,7,11,13,17,19,23)))
    K0=sum(prime(2*n-b) for i,b in enumerate(screened) if i%4!=3)
    budget=max(64,3*(cap(screened)-K0+1))
    spent=len(screened)//4
    pending=[];live=set(screened)
    for phase in (1,2):
        for b in (screened if phase==1 else pending):
            if spent>=budget:break
            if phase==1 and cap(live-{b})==cap(live):
                pending.append(b);continue
            for y in (2*n-b-6,2*n-b+6):
                if spent>=budget:break
                if all(y%f for f in (2,3,5,7,11,13)):
                    spent+=1
                    if prime(y):live.remove(b);break
    alone={b for b in live if not ({b-12,b+12}&live)}
    marked={b for b in live if any((2*n-b)%f==0 for f in (29,31,37))}
    I=sum(len(live & {b-12,b+12}) for b in marked)
    return [cap(live)-K+1,len(marked),I,len(marked&alone)]
if __name__=='__main__':
    for r in csv.DictReader((D/'bounds.csv').open()):
        assert inspect(int(r['n']))==[int(r[k]) for k in ('deficit','marked','incidence','U')],r
with (D/'homogeneous.csv').open() as f:
    h=list(csv.DictReader(f))
assert len(h)==10000 and {int(r['n']) for r in h}==set(range(66551,76551))
for r in h:
    n,a,b,c,d=map(int,r.values())
    assert a+b==c+d==2*n and c-a==b-d==6 and all(prime(x) for x in (a,b,c,d))
