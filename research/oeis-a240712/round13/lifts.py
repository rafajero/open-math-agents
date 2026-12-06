from collections import Counter
from math import gcd
P=9699690
Q=P*23
N=6639326
LEFT=8152511
def branches(n,x):
    if gcd(x*(x+6),Q)!=1: return []
    return [j for j in range(4) if gcd((2*n-x-6*j)*(2*n-x-6*j+12),Q)==1]
def main():
    dist=Counter()
    best=None
    for h in range(23):
        for k in range(23):
            n=N+k*(P//2)
            a=LEFT+h*P
            b=a+780
            while not branches(n,a): a-=1
            while not branches(n,b): b+=1
            while 2*n<b+20: n+=Q//2
            dist[b-a-1]+=1
            if best is None or b-a-1>best[0]:
                best=(b-a-1,n,a,b,branches(n,a),branches(n,b),h,k)
    print(sorted(dist.items()),best)
    length,n,a,b,*_=best
    assert sum(dist.values())==529 and not any(branches(n,x) for x in range(a+1,b))
if __name__=='__main__':main()
