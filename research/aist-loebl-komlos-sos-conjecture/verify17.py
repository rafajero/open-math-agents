"""Reproduce LKS-17 witnesses with both a low parent and deferred high parents."""
from collections import Counter

def example(m,drop,s):
    assert m%2==1 and m>=19 and drop in (0,1) and s in (1,3)
    b=m-s
    a=b-drop
    k=a+b-1
    h=2*m
    u=(m+1)//2
    c=m-u
    n=2*h
    # The nonleaves are a path and A contains the two tips.
    T=[(i,i+1) for i in range(m-1)]
    color=[i%2 for i in range(m)]
    def add(x):
        T.append((x,len(color)))
        color.append(1-color[x])
    for i in range(a-u):add(2*i+1)
    for i in range(b-c):add(0 if i==0 else m+1-2*i)
    assert len(T)==k and color.count(0)==a and color.count(1)==b
    assert all(i<j and color[i]!=color[j] for i,j in T)
    assert {j for i,j in T}==set(range(1,k+1))
    deg=Counter(x for e in T for x in e)
    assert [x for x in range(k+1) if deg[x]>=2]==list(range(m))
    assert 3*a>k+3 and a+c>b+1 and 3*m>2*b+6
    G=[set() for i in range(n)]
    def join(i,j):
        assert i!=j
        G[i].add(j)
        G[j].add(i)
    d=m-3
    for i in range(h):
        for j in range(1,d//2+1):join(i,(i+j)%h)
    mean=k-d
    diff=(mean%2 if s==1 else 4+mean%2)
    for i in range(m):
        for typ,r in enumerate([mean-diff,mean+diff]):
            for j in range(r):join(h+2*i+typ,(2*i+j)%h)
    assert all(len(G[i])==k and sum(v<h for v in G[i])==d for i in range(h))
    assert all(len(G[i])<k for i in range(h,n))
    debt=sum(max(0,(u-1 if i<h else a-1)-sum(v<h for v in G[i])) for i in range(n))
    assert k*h+debt>(m-2)*h+(a-1)*h
    assert (m<=b+1)==(s==1)
    assert s==1 or (m>b+2 and k*h<=(m-2)*h+(a-1)*h)
    # Use one low vertex at position 1. It is adjacent to 0 and 2 and
    # has a free neighbor at 1 to pay for its unique pendant leaf.
    f=list(range(m))
    f[1]=h
    used=set(f)
    for i,j in T[m-1:]:
        assert len(f)==j
        v=1 if i==1 else min(G[f[i]]-used)
        assert v not in used and v in G[f[i]]
        f.append(v)
        used.add(v)
    assert len(used)==k+1 and all(f[j] in G[f[i]] for i,j in T)
    return dict(n=n,k=k,a=a,b=b,m=m,u=u,c=c,drop=drop,s=s,diff=diff,
                saving=debt,slack=(m-2+a-1-k)*h,T=T,f=f)
def rows():
    for m in range(19,65,2):
        for drop in (0,1):
            for s in (1,3):yield example(m,drop,s)
if __name__=='__main__':
    r=list(rows())
    print(len(r),Counter((x['s'],x['drop']) for x in r),min(x['k'] for x in r),max(x['k'] for x in r))
    for x in r[:2]:print({k:v for k,v in x.items() if k not in ['T','f']})
