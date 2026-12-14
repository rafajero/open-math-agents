"""Finite checks for Notch.lean. Put check_ascent.py in the same folder."""
from collections import Counter
from itertools import combinations_with_replacement
from check_ascent import certificate

def price(r,c,i):
    h=(r-1)//2
    if i==c or i<2: return h
    if i==r: return min(h-1,max(0,c-i-2)//2)
    return min(h,(c-i)//2)

def levels(r,c,pos):
    # c represents w. The list includes repetitions.
    a=c-r-1
    free=c-1 not in pos
    previous=(a==2 or (a==3 and (free or r>=7)) or (a==4 and free and r>=7)
              or certificate(r,a,pos))
    p=[price(r,c,i) for i in pos]
    schedule=all(b<=j for j,b in enumerate(sorted(p)))
    test=all(sum(b>n and (r!=2*n+3 or i==c) for i,b in zip(pos,p))+n<len(pos)+int(free)
             for n in range((r-1)//2))
    return tuple(map(int,(previous,schedule,test,previous or r<=5 or schedule or test)))

def wall(r,a):
    # Local rank data. Here r is even, a>=4, d=2, c=r+a+1, m=c.
    # There is an arbitrarily long extension but no positive destination
    # other than w can be used as the tip at the minimum pivot.
    c=r+a+1
    m=c
    w=2*c+3
    f=[1]+[r-2+i for i in range(1,w)]+[r-2]
    out=[set() for _ in f]
    def new(rank):
        f.append(rank);out.append(set())
        return len(f)-1
    for i in range(1,w):
        out[i]={i-1,w if i<c else new(1)}
    t=w
    for b in range(r-3,0,-1):
        y=new(b)
        out[t]={y,new(1)}
        t=y
    top=len(f)
    for x in range(top):
        if x!=w:
            for _ in range(m+1): out[new(0)]={x}
    inc=[set() for _ in f]
    for v,vs in enumerate(out):
        for u in vs:
            assert f[u]<f[v] or f[v]==0
            inc[u].add(v)
    # Good, Reserve, reach, and even the Stage conditions at s=r-3.
    cut=r-3
    assert max(f)>=2*m+2
    for v in range(len(f)):
        if f[v]==0:
            assert not inc[v] and len(out[v])==1
            continue
        if f[v]>1:
            assert len(out[v])==2 and max(f[x] for x in out[v])==f[v]-1
        else: assert not out[v]
        b=cut if v==w else 0
        assert b<f[v] and 2*sum(f[x]==0 or f[x]>b for x in inc[v])+b>=2*m+1
    # Enumerate all capped increasing paths and all possible positive tips.
    frames=[]
    def visit(path):
        j=len(path)
        if j==c:
            for x in out[path[r]]-set(path):
                if 0<f[x]<=c+r-2:frames.append((tuple(path),x))
            return
        for v in inc[path[-1]]:
            if f[path[-1]]<f[v]<=r-1+j:visit(path+[v])
    for v in range(top):
        if f[v]<=r-1:visit([v])
    assert min(f[p[r]] for p,x in frames)==2*r-2
    opt=[(p,x) for p,x in frames if f[p[r]]==2*r-2]
    assert opt==[(tuple(range(c)),w)]
    assert all(x==w and not (inc[w]-set(p)) for p,x in frames)
    assert inc[w]==set(range(1,c)) and len(inc[w]-set(range(c)))==0
    if r==6: assert not levels(r,c,[c-1,c])[-1]
    # This is only an obstruction to the fixed-frame inference.
    # A different pivot works using the extension, outside the cap.
    p=list(range(c,c+c))
    assert all(p[j-1] in out[p[j]] for j in range(1,c))
    v=next(iter(out[p[r]]-set(p)))
    assert all(len(inc[x]-set(p)-{v})>=2 for x in (p[-1],v))
    assert max(f[:w])>c+r-2 and len(f)>2*c+2
    return [len(frames),len(opt),2*r-2,2*r-1,len(inc[w]-set(range(c))),len(f)]

def diagnostics():
    for r in range(4,65):
        for a in range(0,33):
            c=r+1+a
            p=[price(r,c,i) for i in range(c+1)]
            assert p[c-1]==0 and max(p)==(r-1)//2
            g=(r-4)//2
            assert r<=2*g+5 and 2*(g-1)+5<r
            yield 1,'cost',[r,a],[min(p),max(p),g]
    for r in range(5,42,2):
        n=(r-3)//2
        for a in range(3,16):
            c=r+a+1
            for t in range(c+r-2):
                lo=(2*c+2*n-t)//2
                hi=min(c,c+r-2-t)
                if hi>=lo:
                    assert t<=r and (lo>=c-1 or (t==r and lo==hi==c-2))
                yield 2,'tight',[r,a,t],[lo,hi]
    for r in (5,7):
        for d in range(1,5):
            for mask in range(1<<(2*d+6)):
                # Only the initial count matters. Use the weakest allowed.
                P=[0]+[1]*r+[(mask>>j)&1 for j in range(2*d+6)]
                b=max(j for j in range(r,2*d+r+3) if P[j] and j+r-2<=2*sum(P[:j]))
                past=sum(P[:b]);hits=sum(P[b:b+5])
                assert past>=d+r-1 or hits<=2
                yield 3,'window',[r,d,mask],[b,past,hits]
    for c in range(7,14):
        for r in range(4,c-2):
            for bits in range(1,1<<(c+1)):
                pos=[i for i in range(c+1) if bits>>i&1]
                data=levels(r,c,pos)
                assert data[-1]>=data[0] and (data[-1] or r>5)
                yield 4,'support',[r,c,bits],data
    for r in range(4,9):
        c=r+5
        for d in range(1,5):
            for pos in combinations_with_replacement(range(c+1),d):
                data=levels(r,c,pos)
                if r==5 and c-1 in pos and not data[2]:
                    assert pos==(c-1,)+(c,)*(d-1)
                yield 5,'loads',[r,c,*pos],data
    for r in range(6,16,2):
        for a in range(4,12):
            yield 6,'wall',[r,a],wall(r,a)

if __name__=='__main__':
    total=Counter();cov=Counter()
    for n,k,x,y in diagnostics():
        total[k]+=1
        if k=='support':
            cov[x[0],'count']+=1
            cov[x[0],'V']+=y[0]
            cov[x[0],'W']+=y[3]
    print(total, sum(total.values()))
    for r in range(4,11):print(r,*(cov[r,t] for t in ['count','V','W']))
    print('All',*(sum(cov[r,t] for r in range(4,11)) for t in ['count','V','W']))
    print('r=6 a=4',wall(6,4))
