"""P75. Three finite controls. No assertion of a (6,3) counterexample."""
from itertools import combinations as choose,product
import json
def shadows():
    count=equal=0
    for r in range(1,6):
        for s in product(range(1,5),repeat=4):
            sets=[[(i,j) for j in range(n)] for i,n in enumerate(s)]
            A={t for row in product(*sets) for t in choose(row,3)}
            e=sum(s)-4
            assert len(A)>=4+3*e and (len(A)==4+3*e)==(sum(n>1 for n in s)<=1)
            assert (len(list(product(*sets)))>1)==(e>0)
            equal+=len(A)==4+3*e
            count+=1
    return dict(cases=count,tight=equal,anchor_only=[2,1,1,1,1])
def rates():
    count=0
    for p in range(1,26):
        d=next(i for i in range(1,50) if i*(i+1)>=2*p*(p+1))
        w=d*d-(2*p+1)*d+2*p*(p+1)
        assert 5*w>=(4*p+1)*d
        for g in range(26):
            loss=lambda a:(a-p)*(a-p-1)+a*(g-a)
            for a in range(g+1):
                for b in range(g-a,g+1):
                    assert w*(2*g-a-b)<=d*(loss(a)+loss(b))
                    count+=1
                    if g==d and a+b==d: assert loss(a)+loss(b)==w
                    if (p,g,a,b)==(3,5,2,3):assert loss(a)+loss(b)==14<15
    return dict(cases=count,scalar=[3,5,2,3,14,15])
def model(n):
    h,b,u=0,1,2
    W=set(range(3+7*n)); H={h,b,u}
    adj={x:set() for x in W}
    def edge(x,y):
        adj[x].add(y);adj[y].add(x)
    def clique(A):
        for x,y in choose(A,2):edge(x,y)
    def common(A):return W.intersection(*(adj[x] for x in A))
    def proper(f,D):return all(f[x]!=f[y] for x in D for y in adj[x]&D)
    clique(H);f={h:3,b:1,u:0};rows=[]
    for i in range(n):
        j=3+7*i;x,y,z=range(j,j+3);Q={x,y,z};R=set(range(j+3,j+7));rows.append((Q,R))
        clique(Q);edge(b,x);edge(u,y)
        for t,v in product(Q,R|{h}):edge(t,v)
        f.update({x:0,y:1,z:2});f.update(dict.fromkeys(R,3))
    assert proper(f,W) and proper(f,W-H)
    assert any(len(A)==4 and all(x in adj[y] for x,y in choose(A,2)) for A in [rows[0][0]|{h}])
    U=set();C=0
    for Q,R in rows:
        F=common(Q)
        assert F==R|{h} and common(F)==Q and {f[x] for x in Q}=={0,1,2}
        assert not any(adj[v]&F for v in F)
        g=dict(f);g.update(zip(sorted(R),[0,1,2,4]))
        assert proper(g,W-Q) and set(g[v] for v in F)==set(range(5))
        for T,B in rows:assert len(Q-T)<=len(B-R)
        for A in choose(R,3):
            assert common(A)==Q and set(A).isdisjoint(adj[b]|adj[u])
            C+=1
        U|=R
    delta=(n-3)*4*n+2*len(U)-3*n*(n-1)
    assert len(U)==4*n and C==4*n
    return dict(N=n,vertices=len(W),chi=4,kappa=0,Wings=len(U),triples=C,slack_p1=delta,
                fails='rank 8, full system, Best and global saturation')
print(json.dumps([shadows(),rates(),model(25)],indent=2))
