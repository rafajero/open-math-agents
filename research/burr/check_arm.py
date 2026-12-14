"""Local numerical checks for the two counts and Hall. No host search."""
from collections import Counter
from itertools import combinations_with_replacement as multisets

def weight(r, a, j):
    n = r + a
    if j in (-1,0):
        return r+2
    old = r+2 if j<2 else max(r-2,0) if j==r else r
    return min(old, a-1 if j==r else n-j+1)

def cases():
    for r in range(1,13):
        for L in range(1,8):
            for K in range(1,r+L+1):
                for t in range(r+K):
                    J = min(K-1, max(0,r-t)+L-1, r+K-1-t)
                    slack = r+K+L-2-(2*J+t)
                    assert slack >= 0
                    yield 'interior', [r,L,K,t], [J,slack]
    for a in range(1,8):
        L = 2*a-1
        for mask in range(1,1<<L,2):
            P = [i for i in range(L) if mask>>i&1]
            outside = max(0, 2-len(P))
            free = max(outside+sum(i<b or i>=b+a for i in P) for b in P if b+a<=L)
            assert free >= 1
            yield 'slide', [a,mask], free
    for r in range(1,8):
        for a in range(1,7):
            for d in range(1,4):
                for u in multisets(range(-1,r+a+1),d):
                    w = sorted(weight(r,a,j) for j in u)
                    ok = all(2*sum(h>=x for h in w)+x<=2*d+1 for x in w)
                    # Nested lists have the smallest possible unions at fixed list sizes.
                    caps = sorted(max(0,d-x//2) for x in w)
                    greedy = all(i+1<=k for i,k in enumerate(caps))
                    assert greedy==ok
                    s = u.count(r+a)
                    assert w[-1]>2*s+1 or ok
                    if all(j>=1 and j>=r+a-2*s for j in u):
                        assert ok
                    yield 'hall', [r,a,*u], int(ok)
    for h in range(6):
        for a in range(2,25):
            L = a-1
            slack = (2*h+4-L)//2
            assert (slack>=0)==(a<=2*h+5)
            yield 'extend', [h,a], slack
    # One abstract budget. No claim that these numbers force a digraph.
    r,a,d,t = 12,6,2,5
    L=a-1
    m=r+L+d
    ranks=[6+j for j in range(r+L+1)]
    J=list(range(r-1))
    assert all(t<ranks[j]<=r+j and (ranks[j]<=r or j+L>=r) for j in J)
    U=L+1
    assert 2*(len(J)+U)+t==2*m+1 and U-L==d-1
    assert 2*m+1<=2*(d+1)+2*r+2*L
    D=r//2-1
    assert 2*D>a+1 and d+D>a
    yield 'limit', [r,a,d,t], dict(J=len(J),U=U,left=U-L,needed=d)

if __name__=='__main__':
    counts=Counter()
    accepted=0
    for kind,x,y in cases():
        counts[kind]+=1
        if kind=='hall':
            accepted+=y
    print(dict(counts),sum(counts.values()),'Hall accepted',accepted)
