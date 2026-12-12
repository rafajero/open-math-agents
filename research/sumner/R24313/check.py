"""Independent arithmetic certificates. Every record is one size profile."""
import csv,sys
from collections import Counter
def margin(b,c,m,k):
    if min(m-2*b+2-k,m-b-2*c+2-k,m-b-2*c+1)<0:return -10**9
    return (k+1)*(m-k-2*b+3)*(m-k-b-2*c+3)-2*(m-k-1)*(m-k)
def check(a,b,c):
    d=b+c
    m=(252*d-259)//127
    k=30
    gap=margin(b,c,m,k)
    upper=2*(a+d)
    for _ in range(7):upper=(upper+m-2)//2
    if d>=32:
        assert upper <= 2*d-5 and m+3<=2*d
    passed=d>=32 and gap>0
    if d>=148 or (b==c and b>=66):assert passed
    return (a,b,c,m,k,gap,upper,int(passed))
def records():
    for s in range(6,10006):
        r=check(2*s,s,s)
        assert bool(r[-1])==(s>=66)
        yield ('equal',str(s),*r)
    for d in range(148,1001):
        for b in range((d+1)//2,(2*d)//3+1):
            if 2*b!=d:
                yield ('unequal',f'{d}.{b}',*check(d,b,d-b))
    for s in range(6,66):
        d=2*s
        best=None
        for j in (4,7):
            if j==7 and d<32:continue
            m=min(2*d-(j-4),((2**j)*(2*d+3-j)-1-4*d)//(2**j-1)+2)
            for k in range(m-3*s+3):
                v=margin(s,s,m,k)
                best=max(best or (v,m,k,j),(v,m,k,j))
        if best is None:best=(-10**9,0,0,0)
        v,m,k,j=best
        assert v<=0
        yield ('gap',str(s),d,s,s,m,k,v,j,0)
stats=Counter()
out=csv.writer(sys.stdout)
out.writerow(['family','key','a','b','c','m','k','margin','bound_or_steps','passes'])
for r in records():
    out.writerow(r)
    stats[r[0],r[-1]]+=1
print(stats,file=sys.stderr)
