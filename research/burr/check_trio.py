"""Small independent checks of the r=3 argument. Python 3, no packages."""
from itertools import product, combinations_with_replacement
from collections import Counter

def allowed(c, S):
    return c>4 or not S or bool(set(range(2,c)) & S) or {1,c}<=S

def obstruction(d, target):
    # Base positions 0,1,2,3,w=4. The extra zero-rank vertices are suppliers.
    # These small graphs test local inequalities only, without the chi premise.
    m=d+2
    B=set(range(5))
    f=[1,2,3,4,2,1,1,5,6]+[0]*(d+3)
    U=set(range(9,9+d-1))
    P=set(range(9,len(f)))
    A={(1,0),(2,1),(3,2),(3,1),(3,4),(2,0),(3,0),(4,0),(1,5),(1,6),(4,5),(4,6),
       (2,5),(3,5),(7,3),(7,5),(8,7),(8,5)}
    A.add((4,1) if target==1 else (1,4))
    A.add((2,4))
    for x in range(9):
        A.update((y,x) for y in (U if x in (0,target) else P))
    assert not any((b,a) in A for a,b in A)
    assert max(f)>=6 and f[3]==4 and f[0]==1
    for x,r in enumerate(f):
        if r==0:continue
        N={a for a,b in A if b==x}
        O={b for a,b in A if a==x and 0<f[b]<r}
        if r>1:
            assert any(f[b]==r-1 for b in O) and len(O)>=2
        t=int(x==target)
        assert t<r
        I={a for a in N if not f[a] or f[a]>t}
        low={b for b in O if f[b]<=t}
        assert 2*m+1<=2*len(I)+t,(x,d,target,I)
        if t:
            assert 2*m+3<=2*len(I)+len(low)+len(N-I)
            assert 2*m+1<=2*len(I)+len({f[b] for b in low})+len(N-I)
    L=[{a for a,b in A if b==x}-B for x in range(5)]
    assert L[0]==L[target]==U and len(U)==d-1
    assert len(L[2])>=d and len(L[3])>=d
    assert all(len(F)>=d-1 for F in L)
    assert len(L[1])>=d or (4,1) in A
    return [len(F) for F in L]

def cases():
    for c in range(4,14):
        for mask in range(1<<(c+1)):
            S={i for i in range(c+1) if mask>>i & 1}
            ok=allowed(c,S)
            assert ok == (c>4 or S not in [{0},{1},{4},{0,1},{0,4}])
            assert len(S-{0})<3 or ok
            yield 'support',[c,mask],ok
    for c in range(5,11):
        for d in range(6):
            for u in combinations_with_replacement([*range(c-1),c],d):
                # Old tip c becomes c-1. The former source is now leaf zero.
                v=(c-2,)+tuple(c-1 if j==c else j for j in u)
                def edges(c,u):
                    return {(i,i-1) for i in range(1,c)}|{(3,c)}|{(c+1+i,x) for i,x in enumerate(u)}
                def lift(j):
                    return c if j==c-1 else c-1 if j==c else j
                assert {(lift(i),lift(j)) for i,j in edges(c-1,v)}==edges(c,u)
                assert v[0]+1==c-1
                yield 'trim',[c,u],v
    for d in range(1,8):
        for s in product(range(1<<d),repeat=2):
            # Arbitrary pair of lists, repeated with both multiplicities positive.
            for a in range(1,d):
                if min(i.bit_count() for i in s)<d-1 or max(i.bit_count() for i in s)<d:continue
                F=[s[0]]*a+[s[1]]*(d-a)
                for mask in range(1<<d):
                    union=0
                    for i in range(d):
                        if mask>>i&1:union|=F[i]
                    assert mask.bit_count()<=union.bit_count()
                yield 'hall',[d,a,*s],True
    for d in range(1,65):
        for target in (1,4):
            yield 'fixed',[d,target],obstruction(d,target)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    n=Counter(k for k,_,_ in cases())
    print(n,sum(n.values()))
