"""Directed embeddings of subdivided inward trees. A list is a branching
vertex, an integer is the length of a pendant path."""
import json,random,collections,itertools
rng=random.Random(291)
def size(A):
    return 1+sum(x if type(x)==int else size(x)+1 for x in A)
def cost(A):
    sons=[x for x in A if type(x)==list]
    return int(bool(sons))+sum(map(cost,sons))
def cap(A):return size(A)+cost(A)
def maximum(S):return min(S,key=lambda x:len(S&G[x]))
def put(p,y):
    p.insert(next((i for i,v in enumerate(p) if v in G[y]),len(p)),y)
def ham(S):
    p=[]
    for y in sorted(S):put(p,y)
    return p
def subset(S,n):
    assert n<=len(S)
    return set(sorted(S)[:n])
def embed(A,S,z):
    assert len(S)==cap(A) and len(G[z]&S)==len(G[maximum(S)]&S)
    O=S&G[z];I=S-O-{z}
    B=[x for x in A if type(x)==list];L=[x for x in A if type(x)==int]
    links=[];used={z}
    def child(X,D,y,w):
        assert y in D and w not in D and w in I and w in G[y]
        assert not used.intersection(D|{w})
        I.difference_update(D|{w})
        used.update(embed(X,D,y)|{w});links.append((y,w))
    def shrink(D,y,b):
        D=set(D)
        while len(D)>b:
            D.remove(min((D&G[y]) or (D-{y})))
        return D
    def pure():
        for X in B:
            b=cap(X)
            D=subset(I,b+1);w=maximum(D);D.remove(w)
            # choose y maximum, then connector beaten by y, or a sink as connector
            if G[w]&D:
                y=w;w=min(G[y]&D);D.remove(w);D.add(y)
            else:y=maximum(D)
            child(X,D,y,w)
    high=[]
    while B and len(O)>=cap(B[0]):
        X=B.pop(0);b=cap(X)
        D=set(sorted(O,key=lambda x:-len(G[x]&I))[:b]);O-=D
        high.append((X,D,maximum(D)))
    def finish_high(protect):
        for X,D,y in high[::-1]:
            excluded=set()
            if protect:
                for v in O:
                    if len(G[v]&I)==1:excluded.update(G[v]&I)
            w=min((G[y]&I)-excluded)
            child(X,D,y,w)
    paths=[[] for _ in L]
    if B:
        if len(O)==1 and high:O.clear()
        finish_high(True)
        if O:
            stats['mixed']+=1
            X=B.pop(0);b=cap(X)
            D=O|subset(I,b+1-len(O));y=maximum(D)
            if y in I and not (G[y]&I):
                stats['sink']+=1
                D=O|subset(I-{y},b+1-len(O));y=maximum(D)
            w=min(G[y]&I)
            child(X,shrink(D-{w},y,b),y,w)
        pure()
    else:
        spare=int(bool(high))
        runs=[];s=max(0,len(O)-spare)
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
        finish_high(False)
    stats['high']+=len(high)
    for p,l in zip(paths,L):
        while len(p)<l:put(p,I.pop())
        assert all(y in G[x] for x,y in zip(p,p[1:]+[z]))
        assert not used.intersection(p);used.update(p)
    assert len(used)==size(A)
    return used
def make(d):
    return [make(d-1) if d and rng.random()<0.58 else rng.randint(3,8) for _ in range(rng.randint(2,4))]
for i in range(500):
    A=make(1+i%3);n=cap(A);stats=collections.Counter()
    G=[set() for _ in range(n)]
    for a in range(n):
        for b in range(a):
            if rng.getrandbits(1):G[a].add(b)
            else:G[b].add(a)
    S=set(range(n));embed(A,S,maximum(S))
    print(json.dumps(dict(key='tree-'+str(i),tree=A,n=n,stats=stats,result='verified')))
# Deterministic test of the exceptional sink exchange. Root 9 has seven
# predecessors. Vertex 2 is the last vertex of the transitive part in I.
G=[set() for _ in range(10)]
for a,b in itertools.combinations(range(10),2):
    if b==9: win=a if a>=2 else b
    elif a<2 and b>=2: win=a if (a,b) in [(0,2),(0,3),(1,4),(1,5)] else b
    elif a==2: win=b
    else: win=a
    G[win].add(a+b-win)
A=[[3,3]]
stats=collections.Counter()
embed(A,set(range(10)),9)
assert stats['sink']==1
print(json.dumps(dict(key='sink',tree=A,n=10,stats=stats,result='verified')))
