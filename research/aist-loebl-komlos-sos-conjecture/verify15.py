"""Independent boundary witnesses for Far.few_nonleaves, LKS-15. Python 3."""
from collections import Counter

def host(k,u):
    # H=[0,k), V=[k-u,k), U=[0,u). K_{u,u} between U,V and a cycle on H minus these.
    M=[set() for _ in range(2*k)]
    def edge(i,j):
        assert i!=j
        M[i].add(j)
        M[j].add(i)
    for x in range(u):
        for y in range(k-u,k):
            edge(x,y)
    for x in range(u,k-u):
        edge(x,u+(x+1-u)%(k-2*u))
    # Each low is joined to all highs except the high neighbors of its twin.
    for i in range(k):
        for j in range(k):
            if j not in M[i]:
                edge(i,k+j)
    assert all(len(row)==k for row in M[:k]) and all(len(row)<k for row in M[k:])
    return M

def witness(u,drop):
    assert u>=5 and drop in (0,1)
    m=2*u
    # Each parity has u-2 parents bearing 3 leaves. In the even-k version delete one leaf.
    counts=[0]*m
    for i in [*range(0,m-4,2),*range(5,m,2)]:counts[i]=3
    counts[-1]-=drop
    T=[(i,i+1) for i in range(m-1)]
    colors=[i%2 for i in range(m)]
    for i,t in enumerate(counts):
        for _ in range(t):
            T.append((i,len(colors)))
            colors.append(1-i%2)
    k=len(T)
    assert k==8*u-13-drop and 4*m==k+13+drop
    deg=Counter(x for e in T for x in e)
    assert all(i<j and colors[i]!=colors[j] for i,j in T)
    assert set(j for i,j in T)==set(range(1,k+1))
    assert [i for i in range(k+1) if deg[i]>=2]==list(range(m))
    a,b=colors.count(0),colors.count(1)
    assert a==4*u-6-drop and b==4*u-6 and b+6==2*m
    # Check L199, L200 and every pivot in L202, in both orientations.
    old=[]
    for col in [0,1]:
        p,q,d=colors.count(col)-1,u-1,m-4
        l199=p+q+d+min(p,d)
        l200=5*(p+1)-9
        l202=d+2*p+q-max(1+sum(max(0,counts[j]-1) for j in (i-1,i+1)
                              if 0<=j<m) for i in range(col,m,2))
        old.append([l199,l200,l202])
        assert k<min(old[-1]),(u,drop,k,old)
    G=host(k,u)
    X=set(range(k-u))
    Y=set(range(2*k))-X
    assert min(len(G[i]&Y) for i in X)>=u
    assert min(len(G[i]&X) for i in Y if i<k)==u<a
    assert min(len(G[i]&X) for i in Y if i>=k)>=a
    f=[None]*(k+1)
    for i in range(u):
        f[2*i]=i
        f[2*i+1]=(k+i if i%2==0 else k-u+i)
    assert all(f[j] in G[f[i]] for i,j in T[:m-1])
    used=set(f[:m])
    low_count=0
    for low in (True,False):
        for i,j in T[m-1:]:
            if (f[i]>=k)!=low: continue
            options=G[f[i]]-used
            if low:
                options &= X
                low_count+=1
            f[j]=min(options)
            used.add(f[j])
    assert 0<low_count<k+1-m
    assert None not in f and len(set(f))==k+1
    assert all(f[j] in G[f[i]] for i,j in T)
    return dict(k=k,n=2*k,u=u,m=m,a=a,b=b,drop=drop,old=old,low_count=low_count,T=T,f=f)

if __name__=='__main__':
    runs=[witness(u,t) for u in range(5,36) for t in (0,1)]
    print(len(runs),'copies. k from',min(x['k'] for x in runs),'to',max(x['k'] for x in runs))
    print('leaves restored at low parents',sum(x['low_count'] for x in runs))
    print('example', {k:v for k,v in runs[1].items() if k not in ('T','f')})
