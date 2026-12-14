"""Finite checks for Sieve. Run with Python 3 without -O."""
from collections import Counter

def cases():
    for r in range(1,1001):
        b=r//3
        old=2*r+4
        new=2*r-b
        cost=lambda i:max(r+2*i+(r+i)%2,2*r-i)
        assert cost(b)==new and min(map(cost,range(r+1)))==new<old
        yield 'threshold',r,(b,old,new)
    for c in range(4,11):
        for r in range(3,c):
            for mask in range(1<<(c+1)):
                q=mask.bit_count()
                # Bit c represents w and stays present through b=c.
                feasible=[b for b in range(c+1) if (mask>>b).bit_count()>=max(r+b+(r+b)%2,2*r-2*b)]
                assert not (q>=2*r-r//3 and not feasible)
                if r==3:assert bool(feasible)==((mask>>1).bit_count()>=4)
                yield 'profile',(c,r,mask),(q>=2*r+4,q>=2*r-r//3,feasible)
    for r in range(3,31):
        for b in range(r+1):
            for t in range(2*r-1):
                forced=b if t+1>=r+b else 0
                cap=t+1+t%2-2*forced
                assert cap<max(r+b+(r+b)%2,2*r-2*b)
                yield 'cut',(r,b,t),cap
    # The scalar inequalities alone can meet equality with three high targets.
    r,b,t,n,e=3,1,2,3,0
    assert t+1<r+b and n+2*e==t+1==max(r+b,2*r-2*b)-1
    yield 'limit',(r,b,t,n,e),True
if __name__=='__main__':
    c=Counter()
    for k,x,y in cases():
        c[k]+=1
        if k=='profile':
            c['old']+=int(y[0])
            c['uniform']+=int(y[1])
            c['prefix']+=bool(y[2])
    print(c,sum(c[k] for k in ('threshold','cut','profile','limit')))
