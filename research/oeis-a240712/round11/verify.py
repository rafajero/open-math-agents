"""Audit exported spectra, the three adjacent-prime bounds and sharp lower witnesses."""
from collections import defaultdict
from pathlib import Path
from math import gcd
import csv
from core import covers
root=Path(__file__).parent
def edges(P,n,s,B):
    return [(x,j) for x in range(s,s+B) if gcd(x*(x+6),P)==1
            for j in range(4) if gcd((2*n-x-6*j)*(2*n-x-6*j+12),P)==1]
def audit():
    segs=defaultdict(list)
    with (root/'spectra.csv').open() as f:
        for row in csv.DictReader(f):
            p,n,a,b=[int(row[k]) for k in ('wheel','target','first_start','past_last_start')]
            segs[p,n].append((a,b,set(map(int,row['exceptional_primes'].split()))))
    maxrun=defaultdict(int)
    for (p,n),rows in segs.items():
        last=-1
        for a,b,_ in rows+[(a+p,b+p,q) for a,b,q in rows]:
            if a!=last: start=a
            last=b; maxrun[p]=max(maxrun[p],b-start)
    assert maxrun=={2310:54,30030:108,510510:156},maxrun
    print('Worst consecutive starts vulnerable to any prime:',dict(maxrun))
    with (root/'lengths.csv').open() as f:
        for row in csv.DictReader(f):
            P,q,L,n,s=map(int,(row[k] for k in ('wheel','prime','sharp_length','old_target','start')))
            E=edges(P,n,s,L-1)
            found=False
            for a,b in covers(E,q):
                inv=pow(P,-1,q);h=(-a*inv)%q;k=((b-2*n-12+h*P)*inv)%q
                target=n+k*(P//2);lo=s+h*P
                while 2*target-18-(lo+L)<2: target+=P*q//2
                new=P*q
                if not edges(new,target,lo,L-1) and edges(new,target,lo-1,1) and edges(new,target,lo+L-1,1):
                    found=True;break
            assert found,(P,q,L,n,s)
    print('All explicit lower bounds have true bounding sieve survivors.')
    p,n,B=510510,4447,624
    for s in (133027,133034):
        e=edges(p,n,s,B);qs=[q for q in range(19,654) if all(q%d for d in range(2,int(q**.5)+1)) and covers(e,q)]
        print('Disjoint example',n,s,qs)
        assert qs==([19] if s==133027 else [67])
if __name__=='__main__':audit()
