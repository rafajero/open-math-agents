"""Construct exact k-edge examples at three Lean bounds. Python 3."""
from collections import Counter

def witness(family,u):
    assert 6<=u<=40
    if family=='quarter':
        m=2*u-1
        counts=[0 if i%2 else 2 for i in range(m)]
        for i in [0,2,4]:counts[i]-=1
    else:
        drop={'odd':0,'even':1,'surplus':2}[family]
        m=2*u
        counts=[2]*m
        counts[1]=counts[-2]=0
        counts[0]=counts[-1]=1
        if drop:counts[3]-=1
        if drop==2:counts[4]-=1
    T=[(i-1,i) for i in range(1,m)]
    colors=[i%2 for i in range(m)]
    for i,r in enumerate(counts):
        for _ in range(r):
            T.append((i,len(colors)))
            colors.append(1-i%2)
    k=len(T)
    a,b=colors.count(0),colors.count(1)
    deg=Counter(x for e in T for x in e)
    assert len(colors)==k+1 and all(i<j and colors[i]!=colors[j] for i,j in T)
    assert set(j for i,j in T)==set(range(1,k+1))
    assert [i for i in range(k+1) if deg[i]>=2]==list(range(m))
    assert a<=b and 2*m>b+6 and 5*a>k+9
    s=max(0,3*m-2*b-6)
    if family=='quarter':assert a==u and 4*a==k+5 and s==0
    elif family=='surplus':assert s==2 and 4*a>k+5
    else:assert k==6*u-7-drop and 3*m==2*b+6==2*((k+2)//2)+6
    j=u-1
    assert j<=k and j==sum(i%2==0 for i in range(m))-1
    assert 3*m<=2*b+6+s and s*k+j*(j-1)<2*(m-2)*j
    assert 3*(m-2)*k+2*(a-1)*k+j*(j-1)<2*k*k+2*(m-2)*j
    # The highs form a regular circulant. The second copy of each vertex
    # has those complementary neighbors among the highs, and none outside.
    G=[set() for _ in range(2*k)]
    for i in range(k):
        for v in range(1,u+1):
            y=(i+v)%k
            G[i].add(y)
            G[y].add(i)
    for i in range(k):
        for y in range(k):
            if y not in G[i]:
                G[i].add(k+y)
                G[k+y].add(i)
    assert all(len(r)==k for r in G[:k]) and all(len(r)<k for r in G[k:])
    f=list(range(m))
    used=set(f)
    for i,v in T[m-1:]:
        assert len(f)==v
        z=min(G[f[i]]-used)
        f.append(z)
        used.add(z)
    assert len(f)==len(used)==k+1 and all(f[j] in G[f[i]] for i,j in T)
    return dict(family=family,u=u,k=k,n=2*k,m=m,a=a,b=b,s=s,j=j,T=T,f=f)

def rows():
    for name in ('odd','even','quarter','surplus'):
        for u in range(6,41):
            yield witness(name,u)

if __name__=='__main__':
    data=list(rows())
    print(Counter(x['family'] for x in data),'verified copies')
    print('range of k',min(x['k'] for x in data),max(x['k'] for x in data))
    print('beyond Third.side',sum(x['s']>0 for x in data))
