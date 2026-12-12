"""Constructive checks of the bound charging short arms and distance-two links. Child pair (d, subtree), integer = arm."""
import json, random, collections
rng=random.Random(94292)
traces=None
def pick(S,n):
    assert 0<=n<=len(S)
    return set(sorted(S)[:n])
def mx(S):return min(S,key=lambda x:len(G[x]&S))
def put(p,y):p.insert(next((i for i,x in enumerate(p) if x in G[y]),len(p)),y)
def ham(S):
    p=[]
    for x in sorted(S):put(p,x)
    return p
def free(P,k):
    y=mx(P);U=P&G[y]
    if len(U)>=k:
        Q=pick(U,k);return P-Q,y,ham(Q)
    M,v,path=free(P-U-{y},k-len(U)-1)
    return M,v,path+[y]+ham(U)
def end_path(U,J):
    p=ham(U)
    if p and p[-1] not in J and G[p[-1]]&U&J:
        stats['rotate']+=1
        i=next(i for i,v in enumerate(p) if v in G[p[-1]])
        C=p[i:]
        while i and any(p[i-1] in G[v] for v in C):
            v=p[i-1];i-=1
            j=next(j for j,w in enumerate(C) if w in G[v] and v in G[C[j-1]])
            C.insert(j,v)
        j=next(j for j,w in enumerate(C) if w in J)
        p=p[:i]+C[j+1:]+C[:j+1]
    return p
def mixed(O,J,m,k):
    P=O|pick(J,m+k-len(O));a=mx(P)
    if k==1:
        if not G[a]&J:
            P=(P-{a})|pick(J-P,1);a=mx(P)
        w=min(G[a]&J)
        rem=w if w in P else min((G[a]&P) or P-{a})
        return P-{rem},a,[w]
    U=P&G[a];b=min((U&J) or ((P&J)-{a}))
    V=U-{b}
    p=end_path(V,J)
    w=None
    if not U:
        if a not in J:
            w=min(G[a]&J);P.remove(b)
    elif not V or p[-1] in J:put(p,b)
    else:
        w=min(G[p[-1]]&J)
        assert w not in V
        if w in P:
            if b in U:
                if w==b:p.append(b)
                else:put(p,b)
                if p[-1] in J:w=None
        else:
            stats['external']+=1;P.remove(b)
    if len(p)+(w!=None)>=k:
        tail=(p+([] if w is None else [w]))[-k:]
        M=P-set(tail)
        y=mx(M)
        if len(G[y]&M)<len(G[a]&M):
            stats['rival']+=1;a=y
        return M,a,tail
    suffix=[a]+p+([] if w is None else [w])
    M,y,path=free(P-set(suffix),k-len(suffix))
    return M,y,path+suffix
def size(A):return 1+sum(x if type(x)==int else x[0]-1+size(x[1]) for x in A)
def cost(A):
    B=[X for d,X in (x for x in A if type(x)!=int)]
    return int(any(x[0]==2 for x in A if type(x)!=int))+sum(type(x)==int and x<3 for x in A)+sum(map(cost,B))
def cap(A):return size(A)+cost(A)
def valid(p):return all(y in G[x] for x,y in zip(p,p[1:]))
def embed(A,S,z):
    assert len(S)==cap(A) and z in S and len(G[z]&S)==len(G[mx(S)]&S)
    O=S&G[z];I=S-O-{z}
    B=[(d-1,X) for d,X in (x for x in A if type(x)!=int)]
    L=[x for x in A if type(x)==int];m=sum(l<3 for l in L)
    used={z}
    if traces is not None:traces[id(A)]=[z,{},[]]
    def child(X,k,D,y,p):
        assert len(p)==k and valid([y]+p+[z])
        assert len(set(p))==k and not D.intersection(p) and not used.intersection(D|set(p))
        I.difference_update(D|set(p))
        if traces is not None:traces[id(A)][1][id(X)]=p[:]
        used.update(embed(X,D,y)|set(p))
    high=[]
    while B and len(O)>=cap(B[0][1])+B[0][0]-1:
        k,X=B.pop(0);b=cap(X)+k-1
        D=set(sorted(O,key=lambda x:-len(G[x]&I))[:b]);O-=D
        high.append((X,k,*free(D,k-1)))
    def finish(protect):
        for X,k,D,y,p in high[::-1]:
            excluded=set()
            if protect:
                for v in O:
                    if len(G[v]&I)==1:excluded.update(G[v]&I)
            w=min((G[(p or [y])[-1]]&I)-excluded)
            child(X,k,D,y,p+[w])
    paths=[[] for _ in L]
    if B:

        finish(True)
        if O:
            stats['mixed']+=1
            k,X=B.pop(0)
            D,y,p=mixed(O,I,cap(X),k)
            if k>=2:assert O<=D|set(p)
            child(X,k,D,y,p)
        for k,X in B:child(X,k,*free(pick(I,cap(X)+k),k))
    else:
        runs=[];s=max(0,len(O)-m)
        for i,l in enumerate(L):
            r=min(s,l-1)
            if r:runs.append((i,r))
            s-=r
        assert not s
        for i,r in runs[::-1]:
            h=ham(O);v=max(h[r-1:],key=lambda x:len(G[x]&I))
            j=h.index(v);p=h[j-r+1:j+1];O.difference_update(p);paths[i]=p
        for i,_ in runs:
            y=min(G[paths[i][-1]]&I);I.remove(y);paths[i].append(y)
        finish(False)
    stats['pureO']+=len(high)
    for p,l in zip(paths,L):
        while len(p)<l:put(p,I.pop())
        assert len(p)==l and valid(p+[z]) and not used.intersection(p)
        used.update(p)
    if traces is not None:traces[id(A)][2]=paths
    assert len(used)==size(A) and used<=S
    return used
def make(d):
    return [(rng.randint(2,9),make(d-1)) if d and rng.random()<0.55 else rng.randint(1,6) for _ in range(rng.randint(2,4))]
def tournament(n):
    R=[set() for _ in range(n)]
    for a in range(n):
        for b in range(a):
            if rng.getrandbits(1):R[a].add(b)
            else:R[b].add(a)
    return R
if __name__=='__main__':
    for i in range(2000):
        A=make(1+i%3);n=cap(A);stats=collections.Counter()
        G=tournament(n);S=set(range(n));embed(A,S,mx(S))
        print(json.dumps(dict(key='strong-'+str(i),tree=A,n=n,stats=stats,result='verified')))
