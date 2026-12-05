"""Reproduce the period calculation and explain which old branches 13 removes."""
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'round7'))
from verify import measure

def branches(n,x,P):
    return {j for j in range(4) if all(gcd(v,P)==1 for v in
            (x,x+6,2*n-6*j-x,2*n-6*j-x+12))}

def trace(n,start,length):
    for x in range(start+1,start+length):
        old=branches(n,x,2310)
        if old:
            assert not branches(n,x,30030)
            if x%13==0 or (x+6)%13==0:
                why='anchor'
            else:
                why='complement'
            print(x, sorted(old), why)

if __name__=='__main__':
    result=measure(30030)
    print('Lengths, n, left endpoints:',result)
    length,n,start=result[1]
    trace(n,start,length)
