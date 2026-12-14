"""Deterministic independent checks for the mixed-hub argument.
Each output line describes a single test. Python 3 standard library.
"""
from itertools import combinations
from random import Random
import json

def pool(neigh, banned, d, cap):
    """Greedy inclusion-maximal pool. Check every newly created subset."""
    G = set()
    for v in sorted(set(range(len(neigh))) - banned):
        good = True
        for t in range(min(len(G)+1, cap)):
            for old in combinations(sorted(G), t):
                U = set(old) | {v}
                if all(len(neigh[w] - U) <= d for w in U):
                    good = False
                    break
            if not good:
                break
        if good:
            G.add(v)
    for v in set(range(len(neigh))) - banned - G:
        assert len(neigh[v]-G) <= d and len(neigh[v]) < d + cap
    return G

def match(lists):
    """Independent bipartite matching with augmenting paths."""
    owner = {}
    def aug(k, seen):
        for v in sorted(lists[k]):
            if v in seen:
                continue
            seen.add(v)
            if v not in owner or aug(owner[v], seen):
                owner[v] = k
                return True
        return False
    for k in range(len(lists)):
        assert aug(k, set())
    result = [0]*len(lists)
    for v, k in owner.items():
        result[k] = v
    assert len(set(result)) == len(lists)
    return result

def check(pa, qb, i, j, seed):
    r, s, a, b = len(pa), len(qb), sum(pa), sum(qb)
    R, S = r+i, s+j
    k = 1+R+S+a+b
    n = 2*k-2
    rng = Random(seed)
    O, I = [set() for _ in range(n)], [set() for _ in range(n)]
    for z,(u,v) in enumerate(combinations(range(n),2)):
        if ((seed >> z) & 1) if n == 4 else rng.getrandbits(1):
            u,v = v,u
        O[u].add(v)
        I[v].add(u)
    X = {v for v in range(n) if len(O[v]) >= k-1}
    Y = set(range(n))-X
    H = {v for v in X if len(I[v]&X)<R}
    K = {v for v in Y if len(O[v]&Y)<S}
    G, F = pool(I,H,b+R,s), pool(O,K,a+S,r)
    assert X<=F and Y<=G
    for rev,(U,W,o,h,p,q,t,l) in enumerate(((X,G,O,I,pa,qb,i,j),(Y,F,I,O,qb,pa,j,i))):
        for x in sorted(U):
            P = sorted(h[x]&U)[:len(p)+t]
            Q = sorted(o[x]&W)[:len(q)]
            if len(P)<len(p)+t or len(Q)<len(q):
                continue
            B = {x,*P,*Q}
            assert len(B) == 1+len(P)+len(Q)
            weak = [y for y,num in zip(Q,q) for _ in range(num)]
            strong = [y for y,num in zip(P,p) for _ in range(num)]+[x]*l
            g = match([h[y]-B for y in weak])
            z = match([o[y]-B-set(g) for y in strong])
            arcs = ([(y,x) for y in P]+[(x,y) for y in Q]+list(zip(g,weak))+list(zip(strong,z)))
            assert len(B|set(g)|set(z))==k and len(arcs)==k-1
            assert all(v in (I if rev else O)[u] for u,v in arcs)
            return [x,rev,k]
    raise AssertionError("No centre")

def obstruction(t):
    # Target p->x->q, p->u, v->q and t extra children of v.
    k = 5+t
    n = 2*k-3
    x = 2*n
    O = [set() for _ in range(x+1)]
    for a in range(n):
        O[a].update(range(a))
        for b in range(n):
            if b==a:
                continue
            if a==2 and b<=1:
                O[b].add(n+a)
            else:
                O[n+a].add(b)
        if a<k-1:
            O[x].add(n+a)
        else:
            O[n+a].add(x)
    I = [{u for u in range(x+1) if v in O[u]} for v in range(x+1)]
    assert all(not O[u]&I[u] for u in range(x+1))
    assert all(len(O[u]|I[u])>=n for u in range(x+1))
    p, q = n+k-1, n+2
    assert min(len(O[x]),len(O[p]))>=k-1 and x in O[p] and q in O[x]
    assert I[q]=={x,0,1} and 3 in O[p]
    options = [(Q,v,len(O[v]-{Q})) for Q in O[x] for v in I[Q]-{x}]
    assert len(options)==2 and max(d for _,_,d in options)==1<t
    children = [3]+list(range(6,5+t))
    assert len({5,p,4,1,q,*children})==k
    assert {5,1}<=O[p] and 4 in O[5] and {4,*children}<=O[q]
    return [k,n+1,x,5]

if __name__=='__main__':
    for h,(p,q,i,j) in enumerate([((),(),1,1), ((1,),(1,),0,0),
          ((2,1),(1,2),2,0), ((1,),(1,1,1,1),1,0),
          ((1,1,1,1),(1,),0,1), ((),(3,2),3,1), ((3,2),(),1,3)]):
        for seed in range(64 if h==0 else 256):
            print(json.dumps(['hub',h,seed,check(p,q,i,j,seed)]))
    for t in range(2,34):
        print(json.dumps(['block',t,obstruction(t)]))
