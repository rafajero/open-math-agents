"""Independent arithmetic checks. Profiles are unordered within each sign."""
from itertools import product
from collections import Counter
import csv,sys
def partitions(n,m):
    if not n:
        yield ()
    for i in range(min(n,m),0,-1):
        for rest in partitions(n-i,i):
            yield (i,)+rest
def budget(a,b,c):
    need=lambda s:max(1,2*s-2)
    w=max(need(b),b+need(c))
    return (need(a)+w+max(a,b)<=2*(a+b+c)+1 and
            need(a)+need(c)+b+c<=2*(a+b+c)+1)
def general(n,k,l):
    return max(k-2,0)+max(l-2,0)+max(k,l)<=n
def width(t):
    return max([0]+[sum(t[:j])+max(s,2*s-2) for j,s in enumerate(t)])
def checks():
    for n in range(3,21):
        for a in range(1,n-1):
            for I,O in product(partitions(a,a),partitions(n-1-a,n-1-a)):
                k,l=I[0],O[0]
                ok=general(n,k,l)
                assert 3*max(k,l)>n+4 or ok
                if ok:
                    for x,y in ((I,O),(O,I)):
                        assert width(x)+width(y)+y[0]<=2*n-1
                        assert width(y[1:])<=sum(y)
                        assert width(y[1:])+sum(y)+width(x)<=2*n-2
                key='.'.join(map(str,I))+'_'+'.'.join(map(str,O))
                yield 'partition',key,n,k,l,int(ok),int(3*max(k,l)<=n+4)
    for n in range(4,125):
        for a in range(1,n//2+1):
            for c in range(1,(n-1-a)//2+1):
                b=n-1-a-c
                if 2*b>n:continue
                ok=budget(a,b,c)
                if min(a,c)>=2:assert ok==(a<=b+5 and max(a,b)<=2*c+5)
                assert a!=b or b!=c or ok
                yield 'centroid',f'{a}.{b}.{c}',n,a,b,int(ok),int(general(n,a,b))
w=csv.writer(sys.stdout)
w.writerow(['family','key','n','k','l','pass','comparison'])
cnt=Counter()
for r in checks():
    w.writerow(r)
    cnt[r[0],r[-2],r[-1]]+=1
print(cnt,file=sys.stderr)
