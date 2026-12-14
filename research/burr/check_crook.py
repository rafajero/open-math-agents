"""Exact arithmetic checks for L13-Q. Profile counts are not counts of digraphs."""
from collections import Counter
from itertools import combinations_with_replacement
from check_drift import routes
from check_relay import hall,witness

def fee(h):return max(0,h-2)//2

def bounds(r,a,l):
    """Decide Crook.Bounds. The best choice of p is its smallest legal value."""
    b=(r+1)//2
    if a<max(l+1+fee(r), b-l):return False
    def charges(k):
        for u in range(1,k-1):
            if l+fee(u-1)>a:continue
            if u!=1 and u-1+a+l+fee(u-1)-1>=k:continue
            yield k-1-u+r+k-2+max(0,2-u)
    m=r+a+l
    for j in range(max(0,b-l)+1):
        p=max(0, (min(charges(r+j))+2*(a+l)-2*m-1)//2)
        if l+p>a or j+l+p-1>a+2*(l+1):return False
    P=(2*m+2-min(charges(r)))//2
    return (a<=P+2 or l+b+1<=P) and max(2*l+2,l+b)<=P

def lower(r,u):
    w=sorted((0 if i==r else r+2 if i==0 else r if i==1 else r-i for i in u),reverse=True)
    d=len(w)
    ok=all(2*sum(h>=q for h in w)+q<=2*d+1 for q in w)
    assert ok==all(i<=max(0,d-q//2) for i,q in enumerate(w,1))
    if min(u)>=2 and min(u)+2*sum(i>=r-1 for i in u)+1>=r:assert ok
    return ok

def clash(a,l,X,Y):
    # Directly try each admissible interval and all eligible tip leaves.
    N=a+2*(l+1)
    P=X.bit_count()
    if not X&1 or not Y>>a or P<2*l+2 or a+2*l+1>P+Y.bit_count():return None
    if a>P+2 and a+2*l+2>P+Y.bit_count():return None
    for b in range(N+1):
        if X>>b&1:
            W=((1<<a)-1)<<b
            for i in range(N+a+1):
                if (Y&~W)>>i&1 and (X&~(W|1<<i)).bit_count()>=l:
                    return [b,i]
    raise AssertionError((a,l,X,Y))

def cases():
    yield 'fixture',(14,10,1,1),witness()
    for r in range(3,35):
        b=(r+1)//2
        for a in range(0,2*r+1):
            for l in range(1,11):
                old=any(routes(r,a,l,1))
                ok=bounds(r,a,l)
                if a>=l+b and 2*b<=a+1 and 8*b<=2*a+7*l+r+19:assert ok
                if r<=14 and a>=10 and l==1: assert ok
                if a>=r and 3*b<=a+8:assert old or ok
                yield 'bounds',(r,a,l,1),[old,ok]
    for r in range(2,35):
        b=(r+1)//2
        for l in range(1,r//2+1):
            for t in range(2*r+1):
                a=2*r-2
                old=any(routes(r,a,l,t))
                if t<r:
                    d=l+t if t<=l else l
                    s=max(0,fee(r)-(l+t-d))
                    L=max(0,t+b-1-(l if t<=l else 0))
                    J=d+s-1+L
                    F=fee(r+J)
                    assert max(d+s,L,l+F,J+l+F-1-2*(l+t))<=a
                    result=['moderate',d,s,L,J,F]
                else:
                    p=(3*r-3)//2
                    assert l+p<=a and 2*t+l+p-1<=a+2*(l+t)
                    assert r+a<=2*(a+1-b)+2 and r<=2*(r+1-b)
                    result=['plenty',p]
                yield 'uniform',(r,a,l,t),[old,*result]
    for r in range(3,15):
        for d in range(1,5):
            for u in combinations_with_replacement(range(r+1),d):
                ok=lower(r,u)
                old=hall(r,r,u)
                yield 'lower',(r,r,u),[old,ok]
    for a in (2,3):
        l=1
        n=2*a+2*(l+1)+1
        for X in range(1,1<<n,2):
            if X.bit_count()<4:continue
            for z in range(a,n):
                for h in range(a):
                    Y=(1<<z)|(1<<h)
                    v=clash(a,l,X,Y)
                    if v is not None: yield 'windows',(a,l,X,Y),v
    # Local obstruction to replacing the first move by L=r.
    for r in range(3,69):
        b=(r+1)//2
        H=lambda e:max(0,e-b+1)
        e=next(e for e in range(1,2*r) if r+e<=2*H(e)+2)
        assert e==r+2*b-4
        yield 'cost',(r,b),[e,e<=r]

if __name__=='__main__':
    cnt=Counter()
    for k,x,y in cases():
        cnt[k]+=1
        if k in ('lower','bounds') and y[1] and not y[0]:cnt['new_'+k]+=1
        if k=='uniform' and not y[0]:cnt['new_uniform']+=1
    print(dict(cnt))
    print('Tests',sum(v for k,v in cnt.items() if not k.startswith('new_')))
    print('r=14, a=10, l=t=1',bounds(14,10,1))
    print('r=14, a=9, l=t=1',bounds(14,9,1))
    print('r=14, a=10, l=1,t=2 Drift',routes(14,10,1,2))
