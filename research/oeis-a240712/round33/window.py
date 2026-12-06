"""Compare direct endpoint enumeration to the five-position one-anchor criterion."""
import csv
from math import isqrt
from pathlib import Path
from collections import Counter
OUT=Path(__file__).resolve().parent

def sieve(limit):
    p=bytearray([1])*(limit+1);p[:2]=bytes(2)
    for r in range(2,isqrt(limit)+1):
        if p[r]:p[r*r::r]=bytes((limit-r*r)//r+1)
    return p
def arrays(limit):
    p=sieve(limit)
    qual=[bool(p[x] and any(0<=x+d<=limit and p[x+d] for d in (-12,-6,6,12))) for x in range(limit+1)]
    return p,qual,[a for a in range(2,limit-6) if p[a] and p[a+6]]
def run():
    p,Q,A=arrays(58200)
    sums=Counter();latest={}
    for n in range(27001,29001):
        band=27001 if n<=28000 else 28001
        # R31's nearby gap-6 test at both target indices.
        def centered(k):
            for a in A:
                if a>k-6:break
                if p[2*k-a] and p[2*k-a-6]:return True
            return False
        assert all(any(centered(k+d) for d in (-3,0,3)) for k in (n,n+3))
        flags=dict.fromkeys(['triple','one','separate','pure_one'],False);first=0
        lower=upper=False
        for i,a in enumerate(A,1):
            q=2*n-a
            if q<12:break
            l=Q[q] or Q[q-6];u=Q[q] or Q[q+6]
            triple=sum(p[z] for z in (q-6,q,q+6))>=2
            exact=triple or bool(p[q] and (p[q-12] or p[q+12]))
            assert exact==(l and u)
            lower|=l;upper|=u
            flags['triple']|=triple;flags['one']|=exact;flags['separate']=lower and upper
            pure=all(not p[z] for z in (a-12,a-6,a+12,a+18) if z>=0)
            flags['pure_one']|=pure and exact
            if exact and not first:first=i
            if i in (32,64):
                for kind,v in flags.items():sums[band,i,kind]+=v
            if first and i>=64:break
        assert first
        if first>latest.get(band,(0,))[0]:latest[band]=(first,n,A[first-1])
    with (OUT/'results.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow(['n_from','width','two_of_three','one_anchor','separate_allowed','pure_one'])
        for b in (27001,28001):
            for k in (32,64):
                vals=[sums[b,k,t] for t in ('triple','one','separate','pure_one')]
                w.writerow([b,k,*vals]);print(b,k,vals)
            print('latest first one',latest[b])
if __name__=='__main__':run()
