"""Arithmetic and finite diagnostics for Drift. No graph search is claimed."""
from itertools import combinations, combinations_with_replacement
from collections import Counter

def room(x,a,d):
    return x<=1 or (a>=2 and 2*(x//2)<=a+1) or d+x//2<=a

def routes(r,a,l,t):
    assert r>=2
    p=(r-2)//2
    d=l+t
    B=max(0,d+p-1)
    L=max(0,t+r-l-1)
    J=B+L
    F=max(0,p+J-t)
    first=0<a and max(d+p,L,l+F,J+max(0,l+F-1)-2*d)<=a
    S=max(0,p-t)
    L=t+r-1
    J=max(0,l+S-1)+L
    F=(r+J-2)//2
    few=0<a and max(l+S,L,l+F,J+max(0,l+F-1)-2*d)<=a
    many=(3*r-3<=a and l+2*r-2<=a and 3*r<=a+l+3 and r<=t)
    return (r+1<=2*l and room(r-2,a,d),first,few,many)

def mixed(c,r,u):
    # w is encoded by c
    d=len(u)
    for i in range(r,c):
        l=u.count(i)
        if 2*l<r+1:
            continue
        h=r-2 if i==r else r
        A=c-1-i
        if (h<=1 or (A>0 and d+h//2<=A and r+max(0,d+h//2-1)<=i+2*l+2)
            or (room(h,A,d) and r+A+2*d<=i+2*l+2)):
            return i
    return None

def cases():
    # Positive loads at both endpoints. The uniform statement is universal in Lean.
    for r in range(2,22):
        for a in range(3*r-2):
            for l in range(1,9):
                for t in range(1,13):
                    v=routes(r,a,l,t)
                    assert a<3*r-3 or any(v)
                    yield 'pair',(r,a,l,t),v
    # Feasible indicator strings for a deficient free list at w.
    for r in range(2,7):
        L=3*r-3
        c=r+L+1
        for m in range(r):
            for missing in combinations([i for i in range(c) if i!=r],m):
                hit=[int(i not in missing) for i in range(c)]
                b=max(i for i in range(L+1) if hit[r+i])
                H=sum(hit[:b])
                assert b>0 and H>=2*r-2 and r+b<=2*H+2
                good=[e for e in range(1,L+1) if hit[r+e] and r+e<=2*sum(hit[:e])+2]
                assert good
                yield 'move',(r,missing),(b,H,min(good))
    # Check the local obstruction also for larger r, without claiming a digraph.
    for r in range(3,65):
        h=lambda j:max(0,j-(r-1))
        first=next(e for e in range(1,3*r) if r+e<=2*h(e)+2)
        assert first==3*r-4 and first>2*r-2
        yield 'barrier',(r,r-1),(2*r-2,first)
    # Every multiset with c=4..10, r>=2, two to five leaves; includes w.
    for c in range(4,11):
        for r in range(2,c):
            for d in range(2,6):
                for u in combinations_with_replacement(range(c+1),d):
                    i=mixed(c,r,u)
                    crosses=i is not None and any(x<i for x in u) and any(i<x<c for x in u)
                    if i is not None:
                        l=u.count(i)
                        assert 2*l>=r+1 and r<=i<c
                        # Worst legal list sizes for every Hall subset size.
                        for no_anchor in range(d-l+1):
                            for at_anchor in range(l+1):
                                assert no_anchor+at_anchor <= (d if at_anchor else d-l)
                    yield 'mixed',(c,r,u),(i,crosses,c in u)
    # Worst-case cutoff count for the two segments in Drift.gap.
    for r in range(2,14):
        for i in range(r,r+7):
            for A in range(9):
                for b in range(15):
                    l=max((r+2)//2,(r+b-i-1)//2)
                    c=i+1+A
                    def bound(q):
                        if q<i+1+r:
                            C=A+min(i+2,i+1+r-q)
                        else:
                            C=min(A,c+r+b-q-1)
                        return 2*C+q if C>0 else 0
                    worst=max(map(bound,range(c+r+b)))
                    assert worst<=2*c+2*l
                    yield 'cutoff',(r,i,A,b),(l,worst)
if __name__=='__main__':
    counts=Counter()
    for kind,x,z in cases():
        counts[kind]+=1
        if kind=='pair':
            counts['covered']+=int(any(z))
            counts['extra']+=int(any(z) and not z[0])
        if kind=='mixed' and z[0] is not None:
            counts['accepted']+=1
            counts['both_sides']+=int(z[1])
            counts['both_and_w']+=int(z[1] and z[2])
    print(dict(counts))
    print('total',sum(counts[k] for k in ['pair','move','barrier','mixed','cutoff']))
    print('r=14, a=10, l=t=1',routes(14,10,1,1))
    print('r=14, first a with l=t=1',next(a for a in range(50) if any(routes(14,a,1,1))))
