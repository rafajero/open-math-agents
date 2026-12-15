"""LKS-14. A family saturating the exit bound, and a subdivided-path example."""

def sharp(r):
    assert r % 2 == 0 and r >= 4
    k = 3*r
    # [0] centre, C=1..r, B=r+1..3r-1, 2r private lows and r shared lows
    n = 2*k
    N = [0]*n
    def edge(u,v):
        assert u!=v and not N[u]>>v&1
        N[u] |= 1<<v
        N[v] |= 1<<u
    m = 2*r-1
    for i in range(r):
        edge(0,i+1)
        for t in (2*i,2*i+1):
            edge(0,k+t)
            edge(i+1,k+t)
        for j in range(m):
            if j not in (2*i % m, (2*i+1) % m):
                edge(i+1,r+1+j)
    for u in range(1,k):
        for v in range(k+2*r,2*k):
            edge(u,v)
    for j in range(m):
        for d in range(1, (r+2)//2+1):
            if j%2 == 1 and d == 1:
                continue
            edge(r+1+j,r+1+(j+d)%m)
    H = (1<<k)-1
    assert all(N[x].bit_count()==k for x in range(k))
    assert all(N[y].bit_count()<k for y in range(k,n))
    assert all(16*(N[x]&H).bit_count() < 15*k for x in range(k))
    targets = N[0]&H
    for y in range(k,n):
        if N[0]>>y&1:
            targets |= N[y]&H
    targets &= ~1
    assert targets == (1<<(r+1))-2
    assert 3*(targets.bit_count()+1)==k+3
    # The obvious greedy run at x=0 has r disjoint direct paths.
    # Every high vertex has degree exactly k. Test inclusion-minimality via all high subsets.
    count = 0
    if r<=6:
        saved = [0]*(1<<k)
        for S in range(1,H):
            bit = S&-S
            saved[S] = saved[S^bit] | bit | N[bit.bit_length()-1]
            assert saved[S].bit_count()>2*S.bit_count()
            count += 1
        assert count==(1<<k)-2
    return k, count, r, max((N[u]&H).bit_count() for u in range(k))

def path_demo(a):
    # Arbitrarily long path with each edge subdivided and leaves at original vertices.
    assert a>=5
    T = [(i,j) for t in range(a-1) for i,j in [(t,a+t),(t+1,a+t)]]
    T.extend((j%a,2*a-1+j) for j in range(3*a-7))
    k = len(T)
    assert k==5*a-9
    # h highs form a clique with a+1 cyclically consecutive low neighbors.
    h=4*a-9
    G = [set() for _ in range(2*h)]
    for i in range(h):
        G[i]=set(range(h))-{i}
        for offset in range(a+1):
            j=h+(i+offset)%h
            G[i].add(j)
            G[j].add(i)
    assert all(len(G[x])==k for x in range(h))
    assert all(len(G[x])==a+1<k for x in range(h,2*h))
    assert 16*(h-1)<15*k
    p,q=a-1,a-2
    E=h*(h-1)//2
    J=h*(a+1)
    assert E+J>(p+q)*h+p*h-(p+q)*p+p*(p-1)//2
    if a>=6:
        assert J<=q*h+p*h-p*q
    # Place all nonleaves on distinct high vertices, then use free neighbors.
    f=list(range(2*a-1))
    for u,v in T[2*(a-1):]:
        assert v==len(f)
        f.append(min(G[f[u]]-set(f)))
    assert len(set(f))==k+1 and all(f[v] in G[f[u]] for u,v in T)
    return k,T,f

if __name__=='__main__':
    vals=[sharp(r) for r in range(4,42,2)]
    print('sharp',len(vals),sum(v[1] for v in vals),vals[:2],vals[-1])
    vals=[path_demo(a) for a in range(5,35)]
    print('copies',len(vals),vals[0][0],vals[-1][0])
