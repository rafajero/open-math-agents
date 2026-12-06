"""Normalized triples of width <=91 admissible for every target and every old wheel."""
from itertools import combinations,product
from math import isqrt
def prime(x): return x>=2 and all(x%d for d in range(2,isqrt(x)+1))
def shapes(universal=True):
    for w in range(6,91,6):
        for u in range(6,w,6):
            xs=(0,u,w)
            for js in product(range(4),repeat=3):
                vs=[x+6*j for x,j in zip(xs,js)]
                cross=[abs(a-b+l) for coords,h in [(xs,6),(vs,12)]
                       for a,b in combinations(coords,2) for l in (-h,0,h)]
                if 0 in cross or any(any(d%p==0 for d in cross) for p in range(13,max(cross)+1) if prime(p)):continue
                def admissible(p):
                    A={(-x-k)%p for x in xs for k in (0,6)}
                    B={(-v+k)%p for v in vs for k in (0,12)}
                    test=all if universal else any
                    return test(len(A|{(2*n+b)%p for b in B})<p for n in range(p))
                if all(admissible(p) for p in [2,3,5,7,11]):yield (*xs,*js)
if __name__=='__main__':
    for s in shapes():print(*s)
