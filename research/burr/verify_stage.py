"""Recompute a path with uniform external indegree, without reading the leaf locations."""
from itertools import product, combinations
from json import dumps
from verify_turn import budgets, checks, obstruction

def find(c,d,out):
    n=len(out)
    m=c+d-2
    inc=[set() for _ in out]
    for x,L in enumerate(out):
        for y in L: inc[y].add(x)
    f=[0]*n
    t=[None]*n
    ties=0
    for s in range(c):
        pool={v for v in range(n) if not f[v] or f[v]>s}
        while True:
            # A tied vertex x is raised along with every witness-dependent vertex.
            pair=next(((x,y) for x in range(n) if f[x]==s+1
                       for y in sorted(out[x]) if f[y]==s+1),None)
            if pair is not None:
                x,y=pair
                up={x}
                todo=[x]
                while todo:
                    v=todo.pop()
                    for u in inc[v]:
                        if u not in up and f[u]==f[v]+1:
                            up.add(u)
                            todo.append(u)
                assert y not in up
                for u in up: f[u]+=1
                ties+=1
            else:
                x=next((x for x in range(n) if not f[x] and len(inc[x]&pool)+s>=m+1
                        and (not s or any(f[y]==s for y in out[x]))),None)
                if x is None: break
                f[x]=s+1
                t[x]=s
            assert all(r<=1 or any(f[y]==r-1 for y in out[v]) for v,r in enumerate(f))
            if max(f)>=c:
                p=[f.index(c)]
                while len(p)<c:
                    p.append(min(y for y in out[p[-1]] if f[y]==f[p[-1]]-1))
                p=p[::-1]
                assert len(set(p))==c and all(p[i-1] in out[p[i]] for i in range(1,c))
                for v in p:
                    assert t[v]<f[v] and sum(not f[y] or f[y]>t[v] for y in inc[v])+t[v]>=m+1
                slots=[inc[v]-set(p) for v in p]
                assert min(map(len,slots))>=d
                return p,slots,s,ties
        assert all(f[x]!=f[y] for x in range(n) if 0<f[x]<=s+1 for y in out[x])
    raise AssertionError("No long rank")

def test(a,B):
    c,d=len(a),sum(a)
    n=2*(c+d)-2
    mask,j,bits=obstruction(a,B,True)
    out=[set() for _ in range(n)]
    for i,(x,y) in enumerate(combinations(range(c),2)):
        if int(bits,16)>>i&1: out[x].add(y)
        else: out[y].add(x)
    for x in range(c,n):
        for y in range(x):
            if mask>>y&1 and x>=c+j-1: out[y].add(x)
            else: out[x].add(y)
    assert all((y in out[x])!=(x in out[y]) for x,y in combinations(range(n),2))
    p,slots,s,ties=find(c,d,out)
    used=set(p)
    g=[]
    for i,h in enumerate(a):
        for _ in range(h):
            v=min(slots[i]-used)
            assert p[i] in out[v]
            used.add(v)
            g.append(v)
    assert len(used)==c+d
    return [p,g,s,ties,len(set(p)-set(range(c))),min(map(len,slots))]

if __name__=='__main__':
    for c in range(2,13):
        B=budgets(c)
        for a in product(range(3 if c<=7 else 2),repeat=c):
            if any(a) and not checks(a,B)[2]:
                print(dumps(['blocked',''.join(map(str,a)),test(a,B)]))
    # An almost regular tournament: only 1 vertex is above the initial threshold.
    for c in range(2,31):
        for d in range(1,9):
            m=c+d-2
            n=2*m+2
            out=[{(x+i)%(n-1) for i in range(1,m+1)}|{n-1} for x in range(n-1)]+[set()]
            p,L,s,ties=find(c,d,out)
            assert s>=1
            print(dumps(['stress',str(c)+'-'+str(d),[p,s,ties,min(map(len,L))]]))
