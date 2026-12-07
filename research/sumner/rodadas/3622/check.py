"""Exhaustive order-12 audit. Labels are retained inside each unlabelled tree."""
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import json

def tree_key(adj):
    def rooted(v,parent):
        return '('+''.join(sorted(rooted(w,v) for w in adj[v] if w!=parent))+')'
    return min(rooted(v,-1) for v in range(len(adj)))

def trees(n):
    level=[((),)]
    for k in range(1,n):
        nxt={}
        for g in level:
            for v in range(k):
                h=list(g)+[(v,)]
                h[v]+=(k,)
                nxt.setdefault(tree_key(h),tuple(h))
        level=nxt.values()
    return level

@lru_cache(None)
def embeds(arcs):
    return any(all((p[v]-p[u])%7 in (1,2,4) for u,v in arcs)
               for p in permutations(range(7)))

def verify(log=None):
    count=Counter()
    witnesses={}
    host=trees(12)
    assert len(host)==551
    for g in host:
        if not 5<=sum(len(z)==1 for z in g)<=7: continue
        vertices=set(range(12))
        for f in combinations(vertices,5):
            F=set(f)
            if any(F.intersection(g[v]) for v in f):continue
            deg=tuple(sorted(len(g[v]) for v in f))
            if deg not in [(1,1,1,1,3),(1,1,1,2,2)]:continue
            B=sorted(vertices-F)
            ext=[(u,v) for u in f for v in g[u]]
            distinct=len(set(v for u,v in ext))
            edges=[(u,v) for u in B for v in g[u] if u<v and v in B]
            assert len(edges)==4
            for mask in range(16):
                arcs=ext+[e if mask>>i&1 else e[::-1] for i,e in enumerate(edges)]
                tails={u for u,v in arcs}
                if len(tails)!=9 or sum(len(g[v])==1 for v in vertices-tails)>1:continue
                def fits(b):
                    return embeds(tuple(sorted((b.index(u),b.index(v)) for u,v in arcs if u in b and v in b)))
                if not fits(B):continue
                # Enumerate predecessor-closed five-sets with an internal edge.
                for fp in combinations(range(12),5):
                    if not any(u in fp and v in fp for u,v in arcs):continue
                    if any(u not in fp and v in fp for u,v in arcs):continue
                    bp=sorted(vertices-set(fp))
                    if fits(bp):break
                else:fp=None
                key=str((deg,distinct,fp is not None))
                if log is not None:
                    print(json.dumps([arcs,f,distinct,fp],separators=(",",":")),file=log)
                count[key]+=1
                witnesses.setdefault(key,dict(arcs=arcs,F=f,alternative=fp))
    return dict(count=count,witnesses=witnesses)

if __name__=='__main__':
    import sys
    if len(sys.argv)>1:
        with open(sys.argv[1],"w") as log: result=verify(log)
    else: result=verify()
    print(json.dumps(result))
