"""Finite diagnostics for Offset and Trail. Use alongside check_notch.py and check_ascent.py."""
from collections import Counter
from itertools import combinations_with_replacement
from check_notch import levels as old, price

def levels(r,c,pos):
    a=c-r-1
    y=old(r,c,pos)[3]
    free=c-1 not in pos
    test=all(sum(price(r,c,i)>n and (r!=2*n+4 or i==c) for i in pos)+n<len(pos)+int(free)
             for n in range((r-1)//2))
    off=y or r<=6 or test
    mass=r+2*((r-1)//2)<=c+len(pos)
    tip=all(i==c for i in pos) and (2*max(0,a-1)<=r+1 or mass)
    stem=pos.count(c-1)==1 and all(i>=c-1 for i in pos) and (2*a<=r+1 or mass)
    return tuple(map(int,(y,test,off,off or tip or stem)))

def locked(r,a):
    # One request at x(r+1), one at the source. Positive chain indexed by rank.
    assert r>=7 and a>=r-3
    c=r+a+1
    m=c
    p=lambda j:4+j
    v=p(r+1)
    w=4+c
    f=list(range(w))+[4]
    out=[set() for _ in f]
    def new(rank):
        f.append(rank);out.append(set())
        return len(f)-1
    for x in range(2,w):
        out[x]={x-1,new(1)}
    out[w]={3,new(1)}
    out[p(1)]={p(0),w}
    for j in range(4,r-1):
        out[p(j)]={p(j-1),3}
    out[p(r-1)]={p(r-2),p(1)}
    out[p(r)]={p(r-1),w}
    for x in set(range(4,4+c))|{w}:
        if x not in (v,p(r)):out[x].add(v)
    # A second chain gives reach. From rank 7 up all second arcs reach rank 5.
    # A pivot on that chain has rank at least r+5.
    q=[None]+[new(j) for j in range(1,2*m+3)]
    for j in range(2,len(q)):
        out[q[j]]={q[j-1],q[5] if j>=7 else new(1)}
    # All positive vertices except v have private predecessors. Vertex 0 is unused.
    top=len(f)
    for x in range(1,top):
        if x!=v:
            for _ in range(m+1):out[new(0)]={x}
    inc=[set() for _ in f]
    for x,vs in enumerate(out):
        for z in vs:
            assert x not in out[z]
            inc[z].add(x)
    assert max(f)==2*m+2
    for x in range(len(f)):
        if f[x]==0:
            assert not inc[x] and len(out[x])<=1
            continue
        if f[x]>1:
            assert len([z for z in out[x] if 0<f[z]<f[x]])>=2
            assert any(f[z]+1==f[x] for z in out[x])
        if f[x]<=3:assert all(f[x]!=f[z] for z in out[x])
        if f[x]==1:assert not out[x]
        t=3 if x==v else 0
        assert t<f[x] and 2*sum(f[z]==0 or f[z]>t for z in inc[x])+t>=2*m+1
    assert len(inc[v])==c-1
    frames=[]
    def extend(path):
        i=len(path)
        if i==c:
            for z in out[path[r]]-set(path):
                if 0<f[z]<=r+c-2:frames.append((tuple(path),z))
            return
        for z in inc[path[-1]]:
            if f[path[-1]]<f[z]<=r-1+i:extend(path+[z])
    for x in range(1,top):
        if f[x]<=r-1:extend([x])
    best=min(f[path[r]] for path,z in frames)
    opt=[(path,z) for path,z in frames if f[path[r]]==best]
    good=[(path,z) for path,z in frames if len(inc[path[r+1]]-set(path)-{z})>=2
          and len(inc[path[-1]]-set(path)-{z})>=2]
    assert best==r+4 and good
    for path,z in opt:
        assert path[r+1]==v and not (inc[v]-set(path)-{z})
    # Explicitly cover the minimum with the secondary tie breaks as well.
    assert all(f[path[1]]==5 and f[path[0]]==4 for path,z in opt)
    assert all(z==w and path==tuple(range(4,c+4)) for path,z in opt)
    assert all(p(j) not in out[p(j+2)] for j in range(r-1))
    assert w not in out[p(r-1)] and all(f[z]!=1 for z in out[p(1)])
    assert not levels(r,c,[r+1,c-1])[-1]
    # A higher pivot on the second chain leaves ample room.
    alt=(next(iter(out[q[6]]-{q[5]})),*q[6:c+5])
    assert any(path==alt and z==q[5] for path,z in good)
    return [len(f),len(frames),len(opt),best,len(good),min(f[path[r]] for path,z in good)]

def walk(P,R,T,H,K,L):
    # The hypotheses are needed only until the first successful shift.
    assert P[R] and K>=max(3*H,R+H+2) and L>=max(2*T+H,T+2*H)
    j=0
    while sum(P[:j])<T:
        assert P[j+R] and K-sum(P[j:j+K])<=H
        left=T-sum(P[:j])
        assert L-j>=max(2*left+H,left+2*H)
        v=left+H if left<=2*H else 2*H
        i=max(k for k in range(j,j+v+H+1) if P[k+R])
        assert j+v<=i<=L
        j=i
    return j

def edge(h):
    # A binary word meeting the total degree estimate. This is not a host.
    R=2*h+1
    a=h+2
    c=R+a+1
    d=5
    K=c+1
    L=2*d+a
    hits=set(range(h,K))|set(range(K+h,K+h+3))
    assert max(hits)<K+L and len(hits)==K+d-1-h-1
    assert 2*a>R+1 and R+2*h>c+d and L<d-1+2*h
    shifts=[j for j in range(L+1) if R+j in hits]
    assert shifts==list(range(a+2))
    outside=[len(hits-set(range(j,j+K))) for j in shifts]
    assert max(outside)==3
    return [R,a,d,K,L,len(hits),max(outside)]

def diagnostics():
    for r in range(6,65,2):
        for a in range(3,15):
            c=r+a+1
            for t in range(c+r-2):
                lo=(2*c+r-4-t)//2
                hi=min(c-1,c+r-2-t)
                if lo<=hi:
                    assert r-3<=t<=r+1
                    assert lo>=c-(1 if t<=r-2 else 2 if t<=r else 3)
                yield 1,'cut',[r,a,t],[lo,hi]
    for d in range(1,5):
        r=6
        for mask in range(1<<(2*d+7)):
            P=[0,0]+[1]*(r-1)+[(mask>>i)&1 for i in range(2*d+7)]
            b=max(j for j in range(r,2*d+r+4) if P[j] and j+r-4<=2*sum(P[:j]))
            if sum(P[:b])<d+r-1 and sum(P[b:b+5])>2:
                b=next(j for j in range(b+1,b+4) if P[j])
            assert b<=2*d+r+3 and (sum(P[:b])>=d+r-1 or sum(P[b:b+5])<=2)
            yield 2,'window',[d,mask],[b,sum(P[:b]),sum(P[b:b+5])]
    for r in range(4,11):
        for d in range(1,5):
            c=r+5
            for pos in combinations_with_replacement(range(c+1),d):
                data=levels(r,c,pos)
                if r==6 and c-1 in pos and not data[1]:
                    assert pos==(c-1,)+(c,)*(d-1)
                yield 3,'loads',[r,c,*pos],data
    for c in range(7,14):
        for r in range(4,c-2):
            for bits in range(1,1<<(c+1)):
                pos=[i for i in range(c+1) if bits>>i&1]
                data=levels(r,c,pos)
                assert data[-1]>=data[2]>=data[0] and (data[-1] or r>6)
                yield 4,'support',[r,c,bits],data
    for H in range(1,27):
        R=2*H+1
        for a in (H,H+2,2*H):
            for T in range(1,75):
                K=R+a+2
                L=2*T+a+2
                if T+2*H>L:continue
                # Every K-block has exactly H holes. Cycle the block boundary.
                for t in (0,H,R+1):
                    P=[(j-t)%K>=H for j in range(K+L)]
                    assert P[R]
                    j=walk(P,R,T,H,K,L)
                    assert sum(P[:j])>=T and j<=L
                    yield 5,'advance',[H,a,T,t],[j,sum(P[:j])]
    for h in range(9,50):
        yield 6,'binary',[h],edge(h)
    for r in range(7,24):
        for a in range(r-3,r+1):
            yield 7,'pivot',[r,a],locked(r,a)

if __name__=='__main__':
    total=Counter();cov=Counter()
    for n,k,x,y in diagnostics():
        total[k]+=1
        if k=='support':
            cov[x[0],'count']+=1
            for i,t in ((0,'W'),(2,'Offset'),(3,'Trail')):cov[x[0],t]+=y[i]
    print(total, sum(total.values()))
    cols=['count','W','Offset','Trail']
    for r in range(4,11):print(r,*(cov[r,t] for t in cols))
    print('All',*(sum(cov[r,t] for r in range(4,11)) for t in cols))
    print('r=7 a=4',locked(7,4))
    print('word',edge(9))
