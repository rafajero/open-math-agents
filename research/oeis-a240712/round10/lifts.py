from collections import Counter
from math import gcd
P=510510
Q=19
def branches(n,x,p):
    return [j for j in range(4) if all(gcd(p,v)==1 for v in (x,x+6,2*n-6*j-x,2*n-6*j-x+12))]
def boundary(n,x,step):
    while not branches(n,x,P*Q): x+=step
    return x
if __name__=='__main__':
    rows=[]
    for k in range(Q):
        n=9728+k*P//2
        for h in range(Q):
            shift=h*P
            a=boundary(n,222143+shift,-1)
            b=boundary(n,222641+shift,1)
            rows.append((b-a,n,a,b))
    print('frequency of bounding-survivor distance:',sorted(Counter(x[0] for x in rows).items()))
    print('max:',max(rows))
