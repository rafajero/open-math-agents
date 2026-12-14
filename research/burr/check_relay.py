"""Finite checks for L13-O. No third party modules. Run without -O."""
from collections import Counter
from itertools import combinations_with_replacement

def witness():
    # Positive integers name their own rank, 0 is a second vertex of rank 1.
    # Negative names have rank zero and only one predecessor.
    r,a,d=14,10,2
    c=r+1+a
    k=c+1+d
    m,s=c+d-2,10
    V=set(range(-53,90))
    f={v:(max(v,1) if v>=0 else 0) for v in V}
    E={x:set() for x in V}
    E[1].add(0)
    for x in range(2,90):
        E[x].add(x-1)
        E[x].add(0 if x==2 else (x-r+2 if 15<=x<=24 else 1))
    E[25]={24,12,36}|set(range(-53,0))
    for x in range(13,24): E[x].add(25)
    for x in range(26,90):
        if x<=35:E[x].add(25)
        E[x].update(range(11))
        if x>=36:E[x].update(range(36,x))
    for x in range(-53,0):
        E[x].update(set(range(11,90))-{25})
    I={x:{v for v in V if x in E[v]} for x in V}
    assert all(E[x]<=V and not (E[x]&I[x]) and x not in E[x] for x in V)
    assert min(len(E[x])+len(I[x]) for x in V)>=2*k-3
    clique=set(range(36,90))
    assert len(clique)==2*k-2 and all(clique-{x}<=I[x]|E[x] for x in clique)
    # Verify all fields of Wide.Stage and the length required by Relay.lists.
    assert max(f.values())>=2*m+2
    def need(x,j):
        return any(f[y]==j for y in E[x]) and (j<1 or sum(0<f[y]<=j for y in E[x])>=2)
    def bill(x,t):
        return 2*sum(f[v]==0 or t<f[v] for v in I[x])+t
    for x,h in f.items():
        if h>1:assert need(x,h-1)
        if h>0:assert any(bill(x,t)>=2*m+1 for t in range(min(h,s+1)))
        if 1<h<=s:assert all(f[y]!=h for y in E[x])
        if h==1:assert sum(f[y]==1 for y in E[x])<=1
        if h==0:
            assert len(I[x])<=m
            assert all(not need(x,j) or bill(x,j)<=2*m for j in range(1,s))
    assert bill(25,10)>=51 and len(I[25])==21
    # A genuine long candidate for Relay.ranked, with the protected tip at 36.
    g=list(range(11,50))
    assert len(g)==r+1+2*a+2*d and f[g[r]]<=2*r
    assert 36 in E[g[r]] and 36 not in g[:c] and f[36]<=r+len(g)-1
    assert all(0<f[x]<=r+i for i,x in enumerate(g))
    assert all(x in E[y] and f[x]<f[y] for x,y in zip(g,g[1:]))
    assert all(f[g[j]]<=r for j in range(r) for t in range(j+a+1,len(g)) if g[t] in E[g[j]])
    # All rank-decreasing r-step tails from a candidate pivot.
    def tails(x,t):
        if not t:
            yield (x,)
        else:
            for y in E[x]:
                if 0<f[y]<f[x]:
                    for path in tails(y,t-1):yield (x,)+path
    # Stop at a compulsory vertex. Extending can only shrink the free lists.
    def tops(x,t,stop):
        if not t or x==stop:
            yield ()
        else:
            for y in I[x]:
                if f[y]>f[x]:
                    for path in tops(y,t-1,stop):yield (y,)+path
    for x in range(15,25):
        assert all(not {y for y in E[x]-set(path)-{25} if f[y]>0}
                   for path in tails(x,r))
        assert all(25 in path for path in tops(x,a,25))
    # All positive tails contain both possible low tips, and any upper
    # path that skips one of 26..35 must pass through vertex 36.
    low=list(tails(25,r))
    assert low and all({12,24}<=set(p) for p in low)
    cnt=0
    for path in low:
        for top in tops(25,a,36):
            cnt+=1
            used=set(path+top)
            for y in E[25]-used:
                L=I[25]-used-{y}
                R=I[y]-used-{y}
                assert not (L and R and len(L|R)>=2),(path,top,y,L,R)
    # One higher pivot gives an explicit embedding with two distinct leaves.
    spine=list(range(12,37))
    tip,z1,z2=10,-1,11
    assert len(set(spine+[tip,z1,z2]))==k
    assert all(x in E[y] for x,y in zip(spine,spine[1:]))
    assert tip in E[spine[r]] and spine[r] in E[z1] and tip in E[z2]
    return len(V),len(low),cnt

def relay(a,d,mask):
    # Iterated version of the maximum-start argument from Jump.window.
    # A mask describes the path vertices adjacent towards the fork.
    length=2*a+2*d
    assert mask&1 and mask.bit_length()<=length
    stock=max((2*d+a+2)//2,mask.bit_count())
    b=0
    jumps=0
    while True:
        window=(mask>>b)&((1<<a)-1)
        earlier=(mask&((1<<b)-1)).bit_count()
        assert window&1 and b<=2*earlier and b+a<=length
        if earlier>=d or 2*window.bit_count()<=a or a==1:break
        b+=window.bit_length()-1
        jumps+=1
        assert b<=a+2*d and jumps<=d
    available=stock-window.bit_count()
    assert available>=d
    return b,jumps,available

def hall(r,a,u):
    c=r+a+1
    d=len(u)
    def weight(j):
        if j==r:return 0
        if j==0:return r+2
        return min(r+(j==1),c-j)
    w=sorted(map(weight,u),reverse=True)
    ok=all(2*sum(z>=v for z in w)+v<=2*d+1 for v in w)
    # Distinct representatives in the worst case of nested lists.
    assert ok==all(i<=max(0,d-v//2) for i,v in enumerate(w,1))
    if r+1<=2*u.count(r):assert ok
    return ok

def cases():
    for a in range(1,9):
        for d in range(1,10-a):
            if a+d>8 and (a,d)!=(6,3):continue
            for mask in range(1,1<<(2*a+2*d),2):
                yield 'window',(a,d,mask),relay(a,d,mask)
    for r in range(1,8):
        for a in (1,3,6,10):
            for d in range(1,6):
                for u in combinations_with_replacement(range(r+1),d):
                    yield 'hall',(r,a,u),hall(r,a,u)
    for a in range(1,15):
        for t in range(1,a+1):
            for j in range(t,min(2*t,a)+1):
                for l in range(8):
                    remain=2*a+2*(l+t)-j
                    supply=2*(l+t)+a+1-j
                    assert remain>=2*a+2*l and supply>=2*l+a+1
                    yield 'turn',(a,t,j,l),(remain,supply)
    for c in range(3,32):
        for d in range(1,15):
            for free in range(d):
                lower=2*(c+1+d)-3-c-free
                assert lower>c
                yield 'spare',(c,d,free),lower
    yield 'obstruction',(14,10,1,1),witness()

if __name__=='__main__':
    counts=Counter()
    jumps=Counter()
    for k,x,y in cases():
        counts[k]+=1
        if k=='hall' and y:counts['passed']+=1
        if k=='window':
            jumps[y[1]]+=1
            if x[:2]==(6,2):counts['old_gap']+=1
        if k=='obstruction':print('Witness (vertices, lower tails, pruned pairs)',y)
    print('Checks',dict(counts),'jumps',dict(jumps))
    print('Total',sum(counts[k] for k in ('window','hall','turn','spare','obstruction')))
