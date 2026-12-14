"""Reproducible finite diagnostics, independent of the Lean proofs.
Use check_offset.py, check_notch.py and check_ascent.py alongside this file.
"""
from collections import Counter
from itertools import combinations_with_replacement as multi
from check_offset import levels as old
from check_ascent import loss

def band(r,a,s):
    return 2*a<=r+1 and a<=2*s+3 and 3*a<=r+2*s+2 and 4*a<=r+2*s+3

def lower_price(r,c,i):
    assert 0<=i<c
    return 1 if i<r else max(0,c-i-2*(i==r))//2

def mix(r,c,pos):
    return c not in pos and all(x<=j for j,x in enumerate(sorted(lower_price(r,c,i) for i in pos)))

def levels(r,c,pos):
    a=c-1-r
    before=old(r,c,pos)[-1]
    down=all(i<=r for i in pos)
    mixed=mix(r,c,pos)
    s=pos.count(c-1)
    b=s>0 and band(r,a,s)
    crop=not s and (band(r,a-1,1) or all(i<c and (i<r or c<=i+4 or (i==r and c<=i+6)) for i in pos))
    return tuple(map(int,(before,down,mixed,b,crop,before or down or mixed or b or crop)))

def fringe(r,a,s):
    return 2*a<=r+1 and a<=2*s+3 and 3*a<=r+2*s+2 and 4*a<=r+2*s+5

def hard(r,a,s,i):
    return i==r+1 or (i==r and a==2*s+3)

def cluster(r,a,pos):
    return (len(pos)>1 and pos.count(r+a)==1 and
            all(i==r+a or hard(r,a,1,i) for i in pos))

def diagnostics():
    # H1. Bound on the number of certified internal senders.
    for r in range(4,23):
        for a in (1,4,5,12):
            c=r+a+1
            for i in range(r):
                for H in range(i+1,r+1):
                    for t in range(H):
                        D=min(max(i-1,0),H-1-t)
                        P=r-H if H<r else int(i+1<r)
                        M=D+a+2+P
                        assert 2*M+t<=2*c
                        yield 1,'cut',(r,a,i,H,t),M
    # H2. With the shortcut condition removed, a local counting claim fails.
    # Take i=0, H=r, t=r-1, all c other vertices sending to the sink.
    for r in range(4,41):
        for a in range(1,11):
            c=r+a+1
            # Ranks r through r+c-1 along the path, f(w)=r. All qualify.
            E={(j,j-1) for j in range(1,c)}|{(r,c)}|{(j,0) for j in range(1,c+1)}
            assert all((v,u) not in E for u,v in E)
            assert (2,0) in E and 2<r
            M=sum(v==0 for u,v in E)
            assert 2*M+r-1>2*c
            yield 2,'omit',(r,a),2*M+r-1-2*c
    # H3. Compare the tests on the common unit-load domain.
    for c in range(7,14):
        for r in range(4,c-2):
            for mask in range(1,1<<(c+1)):
                pos=tuple(i for i in range(c+1) if (mask>>i)&1)
                v=levels(r,c,pos)
                assert v[0]<=v[-1]
                yield 3,'unit',(r,c,mask),v
    # H4. Checks of uniform prices, with multiplicities represented by s.
    # H5. Check both prices at the two added boundary ranks.
    for s in range(1,12):
        for a in range(2,2*s+4):
            for r in range(4,93):
                if not fringe(r,a,s):continue
                c=r+a+1
                A=[loss(r,a,i) for i in range(c+1)]
                B=[lower_price(r,c,i) for i in range(c)]
                assert A[-2]==B[-1]==0 and max(A)<=s+1 and A[-1]<=s
                expensive=[i for i in range(c) if A[i]>s]
                assert all(B[i]<=s+1 for i in expensive)
                both=[i for i in expensive if B[i]>s]
                if band(r,a,s):
                    assert not both
                    yield 4,'band',(r,a,s),(max(A),len(expensive))
                else:
                    assert all(hard(r,a,s,i) for i in both)
                    yield 5,'edge',(r,a,s),both
    # H6. Reproduce both exploratory sweeps. Do not count overlaps twice.
    # The final component is the acceptance flag, not an existence test.
    for r in range(7,12):
        for a in (4,5,6):
            c=r+a+1
            for d in range(1,8 if a==4 else 4):
                for p in multi(range(c+1),d):
                    ok=levels(r,c,p)[-1]
                    if a==4 and r>=9:
                        assert ok==(not cluster(r,a,p) or r>=11)
                    yield 6,'scan',(r,a,*p),ok
    for r in (13,14,15):
        a=5
        c=r+a+1
        for d in range(1,5):
            for p in multi(range(c+1),d):
                ok=levels(r,c,p)[-1]
                assert ok or (r<15 and cluster(r,a,p))
                yield 6,'scan',(r,a,*p),ok
    # H7. The original indexing and absorption of the unique source
    # request both leave the cluster at a=4, r=9,10 out of this test.
    for r in (9,10):
        c=r+5
        for d in range(2,101):
            p=(r+1,)*(d-1)
            v=levels(r,c,p+(c-1,))
            u=levels(r,c+1,p)
            assert not v[-1] and not u[-1]
            yield 7,'crop',(r,d),(v[-1],u[-1])

if __name__=='__main__':
    assert __debug__
    counts=Counter()
    missed=Counter()
    before=after=0
    for n,kind,x,y in diagnostics():
        counts[n]+=1
        if n==3:
            before+=y[0]
            after+=y[-1]
        if n==6 and not y:
            missed[x[:2]]+=1
    assert counts[3]==196836 and before==194338
    print('groups',sorted(counts.items()))
    print('total',sum(counts.values()))
    print('unit',counts[3],before,after)
    print('missed (r,a)',sorted(missed.items()))
