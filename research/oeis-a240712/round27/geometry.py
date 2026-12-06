"""Audit the boundary rows and the two new geometry restrictions on actual witnesses."""
from math import gcd
from check import prime,nbr,anchors

DELTAS=(-10,-8,-4,-2,2,4,8,10)
W=10010
primes=(2,5,7,11,13)

def shifts(d,k):
    # a=n+h, b=a+d, with a+6+b or a+6+b+12 equal to 2n.
    h=-k-d//2
    return (h,h+6,h+12,h+d,h+d+12)

def wheel():
    alive=set()
    for d in DELTAS:
        for k in (3,9):
            offsets=shifts(d,k)
            alive.update(n for n in range(W) if all(gcd(n+h,W)==1 for h in offsets))
    # Independent CRT count: intersect small-modulus masks row by row.
    blocked={r:[sum((any((t+h)%r==0 for h in shifts(d,k))) << i
                    for i,(d,k) in enumerate((d,k) for d in DELTAS for k in (3,9)))
                for t in range(r)] for r in primes}
    failures=set()
    for n in range(W):
        mask=0
        for r in primes: mask|=blocked[r][n%r]
        if mask==(1<<16)-1: failures.add(n)
    assert failures.isdisjoint(alive) and len(failures)+len(alive)==W
    return failures

def test(bound=24000):
    blocked=wheel()
    trip=[p for p in anchors if prime(p-6) and prime(p+6)]
    nclose=set(); number=0;first=None
    for n in range(301,bound+1):
        for d in DELTAS:
            for k in (3,9):
                h=shifts(d,k)
                if not all(prime(n+t) for t in h):continue
                p=n+h[1];q=2*n-p
                if nbr(p,12) or nbr(q,6):continue
                assert n%3==0 and n%W not in blocked
                nclose.add(n);number+=1
                if first is None:first=(n,n+h[0],n+h[3],p,q)
    # Independent enumeration over prime triplet middles and the two directed partners.
    count=0; targets=set()
    for n in range(301,bound+1):
        for p in trip:
            if p>2*n-2:break
            q=2*n-p
            if not prime(q) or nbr(q,6):continue
            for b in (q-12,q):
                if prime(b) and prime(b+12) and abs((p-6)-b)<12:
                    count+=1;targets.add(n)
    assert (count,targets)==(number,nclose)
    print('blocked mod 10010:',len(blocked),'close witnesses:',number,'targets:',len(nclose),'first:',first)
if __name__=='__main__':
    test()


def count_clean(bound=24000):
    # Lower endpoints of each rectangle. Both left endpoints must be Q6 and both right endpoints Q12.
    stop=2*bound+13
    q6={p for p in anchors if p<stop}
    q12={t for t in range(2,stop) if prime(t) and nbr(t,12) and not nbr(t,6)}
    left=[a for a in sorted(q6) if a+6 in q6]
    right=sum(1<<b for b in q12 if b+12 in q12)
    right_all=right | (right<<6) | (right<<12) | (right<<18)
    sums=0
    for a in left:sums|=right_all<<a
    missing=[n for n in range(301,bound+1) if not (sums>>(2*n))&1]
    # Verify by testing actual ordered endpoint pairs with p+q=2n.
    right_ends={b for b in q12 if b+12 in q12 or b-12 in q12}
    left_ends=sorted({p for a in left for p in (a,a+6)})
    absent=[]
    for n in range(301,bound+1):
        if not any(2*n-p in right_ends for p in left_ends if p<=2*n-2):absent.append(n)
    assert missing==absent
    print('fully exclusive rectangle: missing',len(missing),'first',missing[0] if missing else None,
          'last',missing[-1] if missing else None,'fresh misses',sum(n>=23001 for n in missing))

if __name__=='__main__':
    count_clean()
