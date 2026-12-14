"""Independent construction on tournaments. One line per instance.
Run with verify_mixed.py from the previous commit in the same directory.
"""
import json
from itertools import combinations
from random import Random
from verify_mixed import pool,match

def tournament(n,seed):
    rng=Random(seed)
    out=[set() for _ in range(n)]
    inc=[set() for _ in range(n)]
    for j,(x,y) in enumerate(combinations(range(n),2)):
        flip=(seed>>j)&1 if n==6 else rng.getrandbits(1)
        if flip:
            x,y=y,x
        out[x].add(y)
        inc[y].add(x)
    return out,inc

def path(S,out,c,load,req):
    def grow(z):
        if len(z)==c:
            return z
        options=(S & out[z[-1]]) if z else S
        for v in sorted(options-set(z)):
            if load[v]+len(z)>=req:
                result=grow(z+[v])
                if result:
                    return result
    return grow([])

def check(c,a,u,w,seed):
    t,d,b=len(a),len(u),len(w)
    assert all(sum(z<i for z in a)>=i for i in range(c))
    assert set(w)==set(range(t))
    k=c+t+d+b
    n=2*k-2
    O,I=tournament(n,seed)
    V=set(range(n))
    F=pool(O,set(),b+d+c-1,t)
    h=[len(F & row) for row in I]
    p=path(V-F,O,c,h,t)
    inner=int(not p)
    if inner:
        p=path(F,O,c,h,t+d+c-1)
    assert p and len(set(p))==c
    targets=[p[i] for i in a+u]
    g=match([(I[v] & (F if j<t or inner else V))-set(p) for j,v in enumerate(targets)])
    z=match([O[g[j]]-set(p+g) for j in w])
    arcs=list(zip(p,p[1:]))+list(zip(g,targets))+list(zip([g[j] for j in w],z))
    assert len(set(p+g+z))==k and len(arcs)==k-1 and all(v in O[x] for x,v in arcs)
    return [k,len(F),inner,p]

def comb(c,u,seed):
    d=len(u)
    k=c+d
    assert all(2*sum(j>=i for j in u)+i<=2*d+2 for i in u)
    O,I=tournament(2*k-2,seed)
    p=path(set(range(len(O))),I,c,[2*len(a) for a in I],2*k-3)
    assert p
    z=match([I[p[j]]-set(p) for j in u])
    assert len(set(p+z))==k and all(x in O[y] for x,y in zip(p,p[1:]))
    assert all(p[j] in O[v] for j,v in zip(u,z))
    return [k,p]

def shortfall(seed):
    O=[set() for _ in range(12)]
    for x,y in combinations(range(12),2):
        if 3 in (x,y):
            z=y if x==3 else x
            if z in (0,1,4,5):
                O[z].add(3)
            else:
                O[3].add(z)
        else:
            O[y].add(x)
    for j,(x,y) in enumerate(combinations([6,7,8,9,10,11],2)):
        if (seed>>j)&1:
            O[y].remove(x)
            O[x].add(y)
    I=[{u for u in range(12) if v in O[u]} for v in range(12)]
    p=list(range(5))
    assert all(x in O[y] for x,y in zip(p,p[1:]))
    assert all(2*len(I[i])+i>=11 for i in p) and I[3]-set(p)=={5}
    # Find a full copy with another placement.
    def grow(z):
        if len(z)==5:
            free=I[z[3]]-set(z)
            return z+sorted(free)[:2] if len(free)>=2 else None
        for v in sorted((I[z[-1]] if z else set(range(12)))-set(z)):
            copy=grow(z+[v])
            if copy:
                return copy
    other=grow([])
    assert len(set(other))==7
    return other

if __name__=='__main__':
    cases=[(2,[0],[],[0]), (2,[0,1],[],[0,1,1]),
           (3,[0,0],[1,2,2],[0,1,1]),(4,[0,1,2,3],[],[0,1,2,3]),
           (4,[0,0,1],[0,1,3],[2,2,1,0])]
    for i,args in enumerate(cases):
        for seed in range(32768 if i==0 else 128):
            print(json.dumps(['spine',i,seed,check(*args,seed)]))
    for i,(c,u) in enumerate([(4,[0,3]),(7,[0,1,5,6]),(10,[0,2,3,5,7,9])]):
        for seed in range(256):
            print(json.dumps(['comb',i,seed,comb(c,u,seed)]))
    for seed in range(256):
        print(json.dumps(['shortfall',0,seed,shortfall(seed)]))
