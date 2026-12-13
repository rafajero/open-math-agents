"""Check the arithmetic only. For gap rows, compare all k at maximal m for each budget."""
import csv,sys
from collections import Counter
def margin(b,c,m,k):
    u=m-k
    if min(u-2*b+2,u-b-2*c-1,m-max(2*b-2,b+2*c-2)-1)<0:return -10**9
    return (k+1)*(u-2*b+3)*(16*(u-b-2*c+2)-33)-17*(u-1)*u
def check(a,b,c):
    d=b+c
    m=(252*d-259)//127
    k=17
    gap=margin(b,c,m,k)
    upper=2*(a+d)
    for _ in range(7):upper=(upper+m-2)//2
    if d>=32:
        assert upper <= 2*d-5 and m+3<=2*d
    passed=d>=32 and gap>0 and b<=2*c+5 and b<=3*c
    if d>=84 or (b==c and b>=39):assert passed
    return (a,b,c,m,k,gap,upper,int(passed))
def records():
    for s in range(6,10006):
        r=check(2*s,s,s)
        assert bool(r[-1])==(s>=39)
        yield ('equal',str(s),*r)
    for d in range(84,1001):
        for b in range((d+1)//2,(2*d+5)//3+1):
            if 2*b!=d:
                yield ('unequal',f'{d}.{b}',*check(d,b,d-b))
    for d in range(2560,12560):
        for t,b in enumerate(((d+1)//2,(2*d+5)//3)):
            c=d-b
            a,m,k=3*d,8*d//5,127
            val=margin(b,c,m,k)
            assert val>0 and 2*(a+d)+15*m<=32*d+13
            yield ('long',f'{d}.{t}',a,b,c,m,k,val,4,1)
    for d in range(30000,60000,6):
        k=1
        while 4*k**3<17*d*d:k*=2
        lo=k//2
        while lo+1<k:
            mid=(lo+k)//2
            if 4*mid**3>=17*d*d:k=mid
            else:lo=mid
        for t,b in enumerate((d//2,2*d//3)):
            c=d-b
            m=max(2*b-2,b+2*c-2)+2*k+3
            a=(30*d+13-15*m)//2
            val=margin(b,c,m,k)
            assert 4*(k-1)**3<17*d*d<=4*k**3 and val>0 and m<=2*d and a>=2
            yield ('scale',f'{d}.{t}',a,b,c,m,k,val,4,1)
    for s in range(6,39):
        d=2*s
        best=(-10**9,0,0,0)
        for j in (4,7):
            if j==7 and d<32:continue
            m=min(2*d,(28*d+13)//15) if j==4 else min(2*d-3,(252*d-259)//127)
            for k in range(m+1):
                best=max(best,(margin(s,s,m,k),m,k,j))
        v,m,k,j=best
        assert v<=0
        yield ('gap',str(s),d,s,s,m,k,v,j,0)
stats=Counter()
out=csv.writer(sys.stdout)
out.writerow(['family','key','a','b','c','m','k','margin','bound_or_steps','passes'])
for r in records():
    out.writerow(r)
    stats[r[0],r[-1]]+=1
    if r[0]=='unequal' and r[3]>2*r[4]:stats['extra']+=1
print(stats,file=sys.stderr)
