"""End-to-end verification of the oriented-link corollary. No assumptions
about tournament connectivity or nonabsorption are needed for this family."""
import collections,json,random,strong as b
rng=random.Random(9292)
def tree(H,mode):
    E=[];n=H
    for v in range(H):
        if v:
            p=0 if mode==0 else rng.randrange(v)
            d=rng.randint(3,7);path=[v]+list(range(n,n+d-1))+[p];n+=d-1
            for j,(x,y) in enumerate(zip(path,path[1:])):
                inward=(mode in (0,1) or (mode==2 and j!=1) or (mode==3 and rng.getrandbits(1)))
                E.append((x,y) if inward else (y,x))
        for _ in range(rng.randint(1,4)):E.append((v,n));n+=1
    return n,E
def order(G):
    p=list(range(len(G)))
    while True:
        for i,x in enumerate(p):
            gain=0
            for j in range(i+1,len(p)):
                gain+=-1 if p[j] in G[x] else 1
                if gain>0:
                    p.insert(j,p.pop(i));break
            else:continue
            break
        else:return p
def verify(i,H,mode):
    n,E=tree(H,mode);N=2*n-2
    G=b.tournament(N)
    for x in range(1,N):
        G[x].discard(0);G[0].discard(x)
        if x<=4:G[0].add(x)
        else:G[x].add(0)
    sig=min(min(len(x),N-1-len(x)) for x in G)
    b.G=G;b.stats=collections.Counter();b.traces={}
    adj=[[] for _ in range(n)];up=[[] for _ in adj];down=[[] for _ in adj]
    for x,y in E:adj[x].append((y,1));adj[y].append((x,0))
    root=next(v for v in range(n) if all(d for _,d in adj[v]))
    Q=[(root,-1)]
    for x,p in Q:
        for y,d in adj[x]:
            if y==p:continue
            Q.append((y,x));(up if d else down)[x].append(y)
    pieces={};terms={};nodes={};turns=set()
    def part(v):
        A=[];nodes[id(A)]=(v,[],[])
        for u in down[v]:
            a=[u]
            while len(down[a[-1]])==1:a.append(down[a[-1]][0])
            if not down[a[-1]]:
                A.append(len(a));nodes[id(A)][2].append(a[::-1])
                if len(a)<3:
                    assert a[-1]>=H and up[a[-1]] and a[-1] not in turns
                    turns.add(a[-1])
            else:
                assert len(a)>=3
                X=part(a[-1]);A.append((len(a),X));nodes[id(A)][1].append((X,a[:-1][::-1]))
        return A
    for children in up:
        for v in children:
            stem=[v]
            while len(down[stem[-1]])==1:stem.append(down[stem[-1]][0])
            A=part(stem[-1]) if down[stem[-1]] else None
            pieces[v]=(stem,A)
            terms[v]=len(stem)+(b.cap(A)-1 if A else 0)
    extra=sum(terms.values())-n+1
    assert extra==len(turns)<H and 2*extra+1<=sum(map(bool,up))
    P=order(G);img={root:P[0]};pre={P[0]:root};taken={P[0]}
    def add(v,x):
        assert x not in pre and v not in img
        img[v]=x;pre[x]=v
    def trace(A):
        z,links,arms=b.traces[id(A)]
        v,sub,tips=nodes[id(A)];add(v,z)
        for X,a in sub:
            for u,x in zip(a,links[id(X)]):add(u,x)
            trace(X)
        for a,p in zip(tips,arms):
            for u,x in zip(a,p):add(u,x)
    for j,x in enumerate(P):
        if x not in pre:continue
        v=pre[x];avail=[y for y in P[j+1:] if y in G[x] and y not in taken]
        for u in up[v]:
            stem,A=pieces[u];t=terms[u];S=set(avail[:t]);del avail[:t]
            assert len(S)==t
            taken.update(S)
            if A is None:
                for w,y in zip(stem[::-1],b.ham(S)):add(w,y)
            else:
                D,y,tail=b.free(S,len(stem)-1)
                for w,q in zip(stem[:-1][::-1],tail):add(w,q)
                b.embed(A,D,y);trace(A)
    assert len(img)==len(set(img.values()))==n and all(img[y] in G[img[x]] for x,y in E)
    print(json.dumps(dict(key='full-'+str(i),n=n,H=H,mode=mode,semidegree=sig,extra=extra,stats=b.stats,result='verified')))
for i in range(240):verify(i,rng.randint(4,13),i%4)
