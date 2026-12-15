"""Explicit host, tree, and injective certificate for each profile. LKS-20."""
def trial(a,offsets=(3,-1,-1,-1)):
    assert a%4==2 and a>=10
    k=2*a-1
    h=4*a
    n=2*h
    p=a-1
    m=a+3
    G=[set() for _ in range(n)]
    def add(x,y):
        assert x!=y and x not in G[y]
        G[x].add(y)
        G[y].add(x)
    for x in range(h):
        for j in range(1,a//2+1):
            add(x,(x+j)%h)
        for i,d in enumerate(offsets):
            t=len(offsets)
            assert (p+d)%t==0
            for j in range((p+d)//t):
                add(x,h+(i+t*(x//t+j))%h)
    assert all(len(G[x])==k for x in range(h))
    low=list(map(len,G[h:]))
    assert all(v==p+offsets[i%len(offsets)]<k for i,v in enumerate(low))
    # Alternating path with an odd number of vertices, then leaves at distinct positions.
    parents=[0,m-1]+list(range(2,m-1,2))[:a-m//2-2]+list(range(1,m-1,2))[:a-(m+1)//2]
    T=[(i,i+1) for i in range(m-1)] + [(i,m+j) for j,i in enumerate(parents)]
    assert len(T)==k and len(set(parents))==len(parents)
    col=[i%2 for i in range(m)]+[1-i%2 for i in parents]
    assert sum(col)==a and all(col[x]!=col[y] for x,y in T)
    assert sum(sum(i in e for e in T)>=2 for i in range(k+1))==m
    f=list(range(m))
    used=set(f)
    for i in parents:
        f.append(min(G[f[i]]-used))
        used.add(f[-1])
    assert len(set(f))==k+1 and all(f[x] in G[f[y]] for x,y in T)
    left=sum(max(0,p-x) for x in low)
    right=sum(max(0,x-p) for x in low)
    return dict(n=n,k=k,a=a,h=h,m=m,T=T,f=f,lo=left,hi=right,offsets=offsets)
def sample():
    for a in range(10,175,4):
        z=trial(a)
        assert z["lo"]<z["h"]<z["lo"]+z["hi"]
        yield z
if __name__=="__main__":
    print(len(list(sample())),"strict examples checked")
