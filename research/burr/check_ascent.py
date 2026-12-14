"""Finite diagnostics for Ascent.lean. Run with python3 and assertions enabled."""
from itertools import product, combinations
from collections import Counter

def half(x):
    return max(0, (x+1)//2)

def loss(r,a,i):
    # i=c represents w. Natural subtraction in Lean saturates at zero.
    if i==r+a+1:
        return half(2*a+1-r)
    if i<r:
        b=max(0,i-1)
        u=min(b,a-1)
        return half(max(b+u+2-r,2*u+a+2-r))
    e=int(i!=r)
    return half(max(r+a+2*e-i-4,r+4*a+2*e-2*i-3))

def certificate(r,a,positions):
    # Check the rank condition on the sorted list of losses (zeros first).
    return all(v<=j for j,v in enumerate(sorted(loss(r,a,i) for i in positions)))

def local(d,extended):
    # The first frame is bad, a second one works on the very same graph.
    r,a,c,w=4,3,8,8
    m=c+d-1
    f=[*range(1,9),9]+[5]*6+[10]*15
    E={(i,i-1) for i in range(1,8)}
    E.update({(4,w),(4,7),(5,7),(w,7),(6,w),(w,9)})
    E.update((7,j) for j in range(9,15))
    E.update((j,3) for j in range(9,15))
    E.update((j,w) for j in range(15,30))
    if extended:
        for j in range(9,15):
            z=len(f)
            E.update({(z,j),(z+1,z),(z+2,z+1)})
            f.extend([6,7,8])
    marked=len(f)
    for j in range(marked):
        for _ in range(d-1 if j==7 else m+1):
            E.add((len(f),j))
            f.append(0)
    I=[set() for _ in f]
    O=[set() for _ in f]
    for u,v in E:
        assert (v,u) not in E and f[u]!=f[v]
        O[u].add(v)
        I[v].add(u)
    def reaches(j,b,avoid):
        if b==0:
            return True
        return any(v not in avoid and f[v]>r and reaches(v,b-1,avoid|{v}) for v in I[j])
    def charge(j):
        return [b+sum(f[v]>r and reaches(v,b,{j,v}) for v in O[j]) for b in range(a+1)]
    def score(j,t):
        inside=sum(f[i]==0 or f[i]>t for i in I[j])
        return 2*inside+t+(min(2*a+1,sum(f[i]>r for i in O[j])) if t==r else 0)
    for j,k in enumerate(f):
        if k==0:
            assert not I[j] and all(score(j,f[v])<=2*m for v in O[j] if f[v]<r)
            continue
        assert k==1 or any(f[i]+1==k for i in O[j])
        assert score(j,4 if j==7 else 0)>=2*m+1
        # The necessary reverse walks in the proof of the coloring.
        for y in O[j]:
            if r<k<=f[y]:
                frontier={y}
                for _ in range(f[y]-k):
                    frontier={v for u in frontier for v in O[u] if f[v]+1==f[u]}
                assert j in frontier,(j,y,frontier)
    table=charge(7)
    sharp=score(7,r)-7+min(7,*table)
    assert (sharp>=2*m+1)==extended
    assert table[0]==7
    if extended:
        assert all(score(j,0)>=2*m+1 for j in range(marked) if j!=7)
        assert min(table)==7 and table[3]>=7
    # Every stage has zero on the private sources by 2m+1>r+2a+1.
    # A positive rank is bounded by a simple directed path length in vertices.
    assert 2*m+1>r+2*a+1 and all(not I[j] for j in range(marked,len(f)))
    def paths(u,seen=()):
        yield (u,)
        for v in O[u]:
            if v not in seen:
                for tail in paths(v,seen+(u,)):
                    yield (u,)+tail
    limits=[max(map(len,paths(j))) for j in range(marked)]
    assert [p for p in paths(w) if len(p)>=9]==[tuple(range(8,-1,-1))]
    # Rank 9 at w forces equality on the spine; all others are at their maxima.
    assert all(limits[j]==f[j] for j in range(8,marked))
    # With rank at most 8 at w, all 15 pendant predecessors have rank at most 9.
    assert sum(limits[:8])+8+sum(limits[9:15])+15*9+sum(limits[30:])<sum(f)
    B=set(range(c+1))
    assert f[w]>=r and w in O[r] and f[3]==r
    assert all(f[i]<f[i+1] and i in O[i+1] for i in range(c-1))
    for i in range(r):
        assert f[i]<=r
        assert all(f[i]<j for j in range(i+2,r+1) if i in O[j])
    assert score(7,r)==2*m+1 and I[7]&B=={4,5,w}
    assert len(I[7]-B)==d-1
    assert len(set(f))<2*(c+d)   # A proper coloring. No Burr counterexample.
    other=[1,2,3,9,7,w,4,5]
    tip=10
    assert all(other[j-1] in O[other[j]] for j in range(1,c)) and tip in O[other[r]]
    alt=set(other)|{tip}
    assert len(alt)==c+1 and len(I[other[-1]]-alt)>=d
    return [len(f),score(7,r),len(I[7]-B),len(I[other[-1]]-alt),table,sharp]

def diagnostics():
    # One vertex per high rank, all mandatory steps and optional chords.
    # Retain patterns passing the necessary pin test for the consecutive chain.
    for n in range(2,7):
        pairs=[(i,j) for i,j in combinations(range(n),2) if i+1<j]
        for states in product(range(3),repeat=len(pairs)):
            edges=[(i,i-1) for i in range(1,n)]
            edges.extend((i,j) if x==1 else (j,i) for (i,j),x in zip(pairs,states) if x)
            for a in range(2,5):
                if any(i+a<n and not (j+1==i or i<j<=i+a) for i,j in edges):
                    continue
                colors=[n-1-i if i+a>=n else a+i%(a+1) for i in range(n)]
                assert max(colors)<=2*a and all(colors[i]!=colors[j] for i,j in edges)
                yield 1,'palette',[n,a,states],colors
    for r in range(4,16):
        for a in range(2,13):
            c=r+a+1
            N=half(max(a-1,3*a-r,4*a-r-3))
            for i in range(c+1):
                b=loss(r,a,i)
                assert b<=N
                if a==2 or (a==3 and r>=7):
                    assert b<=1 and (i!=c-1 or b==0)
                for t in range(r+1):
                    if i<r:
                        for H in range(t+1,r+2): # H=r+1 also represents all larger H
                            if H<r:
                                J=min(max(0,i-1),H-1-t)+r-H+2+a
                            else:
                                J=min(max(0,i-1),r-t+a-1)+2+a
                            cost=t+(a if t==r else 0)
                            assert 2*J+cost<=2*c+2*b
                            yield 2,'lower',[r,a,i,t,H],[J,cost,b,N]
                    else:
                        if i==c:
                            J=c-t
                        else:
                            J=min(i-1,r-t+a-1)+(c-i-1)+int(i!=r)
                        cost=t+(2*a+1 if t==r else 0)
                        assert 2*J+cost<=2*c+2*b
                        yield 3,'upper' if i<c else 'tip',[r,a,i,t],[J,cost,b,N]
    for c in range(7,14):
        for r in range(4,c-2):
            a=c-1-r
            for bits in range(1,2**(c+1)):
                pos=[i for i in range(c+1) if bits>>i&1]
                free=c-1 not in pos
                old=a==2 and free
                direct=certificate(r,a,pos)
                new=direct or a==2 or (a==3 and (free or r>=7)) or (a==4 and r>=7 and free)
                assert not old or new
                assert all(loss(r,a,i)<=0 or sum(loss(r,a,j)<loss(r,a,i) for j in pos)>=loss(r,a,i)
                           for i in pos)==direct
                yield 4,'support',[r,a,bits],[int(old),int(direct),int(new)]
    for d in range(1,65):
        for extended in [False, True]:
            yield 5+int(extended),'reinforced' if extended else 'local',[4,3,d],local(d,extended)

if __name__=='__main__':
    counts=Counter()
    hits=[0]*3
    for _,kind,x,y in diagnostics():
        counts[kind]+=1
        if kind=='support':
            hits=[a+b for a,b in zip(hits,y)]
    print(counts,sum(counts.values()))
    print('Chord, Schedule alone, Ascent.eligible',hits)
    print('local examples d=1',local(1,False),local(1,True))
