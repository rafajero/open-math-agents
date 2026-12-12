"""Construct and check inward chains. Only the interval inequalities needed
by the proof are required of the vertex order, so global optimization is unnecessary."""
import itertools,random,json
rng=random.Random(24291)
def order(G):
    a=list(range(len(G)))
    # Every edit strictly increases the number of forward arcs.
    while True:
        for j,z in enumerate(a):
            loss=0
            for i in range(j-1,-1,-1):
                loss+=1 if a[i] in G[z] else -1
                if loss>0:
                    a.insert(i,a.pop(j));break
            else:
                I=set(a[:j])-G[z]
                O=sorted(set(a[:j])&G[z],key=lambda x:len(G[x]&I))
                deg=0
                for k,x in enumerate(O,1):
                    deg+=len(G[x]&I)
                    if 4*deg<k*(k+3):
                        T=set(O[:k])
                        a[:j+1]=[x for x in a[:j+1] if x not in T]+[x for x in a[:j] if x in T]
                        break
                else:continue
            break
        else:return a
def ham(S):
    p=[]
    for v in sorted(S):
        p.insert(next((i for i,w in enumerate(p) if w in G[v]),len(p)),v)
    return p
def star(S,lens,x=None):
    z=S[-1];O=set(S[:-1])&G[z];I=set(S[:-1])-O
    assert x is None or x in G[z]
    paths=[[] for _ in lens]
    runs=[];remaining=len(O)
    for idx,l in enumerate(lens):
        r=min(l-1,remaining)
        if r:runs.append((idx,r))
        remaining-=r
    assert not remaining
    runs.reverse()
    def reserve(i,T,pending):
        if not T:
            if pending:return min(G[x]&I)
            return None
        h=ham(T);idx,r=runs[i];assert len(T)-r>=4*(len(runs)-i-1)
        cand=h[r-1:]+([x] if pending else [])
        v=max(cand,key=lambda y:len(G[y]&I))
        if v==x:
            reserve(i,T,False)
            return min(G[x]&I)
        j=h.index(v);p=h[j-r+1:j+1]
        w=reserve(i+1,T-set(p),pending)
        y=min((G[v]&I)-{w});I.remove(y);paths[idx]=p+[y]
        return w
    w=reserve(0,O,x is not None)
    if x is not None:I.remove(w)
    for l,p in zip(lens,paths):
        while len(p)<l:
            y=I.pop();p.insert(next((j for j,v in enumerate(p) if v in G[y]),len(p)),y)
    return paths,w
def size(C):return sum(1+sum(lens)+k for k,lens in C)
def chain(A,C):
    k,lens=C[-1];z=A[-1]
    if len(C)==1:
        paths,_=star(A,lens)
        return [z],paths,[],[]
    b=size(C[:-1]);x=A[b+k-2]
    if z in G[x]:
        centers,arms,links,cases=chain(A[:b],C[:-1])
        link=A[b-1:b+k-1]+[z]
        paths,_=star(A[-1-sum(lens):],lens)
        cases.append('direct')
    else:
        centers,arms,links,cases=chain(A[1:b+1],C[:-1])
        paths,w=star(A[b+k-1:],lens,x)
        link=A[b:b+k-1]+[w,z]
        cases.append('mixed')
    return centers+[z],arms+paths,links+[link],cases
def check(key,C):
    A=order(G)
    centers,arms,links,cases=chain(A,C)
    seen=set(centers);assert len(seen)==len(C) and centers[-1]==A[-1]
    def directed(p):return all(y in G[x] for x,y in zip(p,p[1:]))
    for i,p in enumerate(links):
        assert p[0]==centers[i] and p[-1]==centers[i+1] and len(p)==C[i+1][0]+1 and directed(p)
        seen.update(p[1:-1])
    it=iter(arms)
    for z,(_,lens) in zip(centers,C):
        for l in lens:
            p=next(it);assert len(p)==l and directed(p+[z]);seen.update(p)
    assert len(seen)==size(C)-len(C)+1
    print(json.dumps(dict(key=key,n=len(A),chain=C,cases=cases,result='verified')))
for k in range(120):
    C=[(rng.randint(2,7) if j else 0,[rng.randint(5,10) for _ in range(rng.randint(1,2))]) for j in range(rng.randint(2,5))]
    G=[set() for _ in range(size(C))]
    for a,b in itertools.combinations(range(len(G)),2):
        if rng.getrandbits(1):a,b=b,a
        G[a].add(b)
    check('exact-'+str(k),C)
