"""Generate unlabeled oriented five-leaf trees modulo total arc reversal.
Vertex keys use 2*p for an incoming leaf and 2*p+1 for an outgoing leaf.
The low five bits of a witness mask mark leaves in sorted key order.
"""
import itertools as it
import json
from collections import Counter
from functools import lru_cache
from pathlib import Path

def skeletons(m):
    perms=list(it.permutations(range(m)))
    seen=set()
    for parents in it.product(*(range(i) for i in range(1,m))):
        e=tuple(sorted((p,i) for i,p in enumerate(parents,1)))
        if e in seen: continue
        aut=[]
        for p in perms:
            v=tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in e))
            seen.add(v)
            if v==e: aut.append(p)
        yield e,aut

def orientations(e,aut):
    seen=set()
    for bits in it.product(range(2),repeat=len(e)):
        arcs=tuple(sorted((b,a) if flip else (a,b) for (a,b),flip in zip(e,bits)))
        if arcs in seen: continue
        sym=[]
        for p in aut:
            for flip in range(2):
                v=tuple(sorted((p[b],p[a]) if flip else (p[a],p[b]) for a,b in arcs))
                seen.add(v)
                if v==arcs:sym.append((p,flip))
        yield arcs,sym

@lru_cache(None)
def candidates(key):
    answer=[]
    for mask in range(1,32):
        size=mask.bit_count()
        groups=tuple(sorted({x for i,x in enumerate(key) if mask>>i&1}))
        if size<2 or any((x^1) in groups for x in groups):continue
        if max(sum(x%2==b for x in groups) for b in [0,1])>2*(size-2)+1:continue
        answer.append((mask,groups,size))
    return answer

def classify(key,arcs):
    cost=Counter(2*x for x,_ in arcs)+Counter(2*y+1 for _,y in arcs)
    allowed=[(mask,gs,k) for mask,gs,k in candidates(key) if all(cost[x]+2<=k for x in gs)]
    best=None
    for pin in sorted(set(key)):
        remaining=[(mask,gs,k) for mask,gs,k in allowed if pin not in gs]
        links=set()
        for mask,gs,k in remaining:
            if k!=2 or len(gs)!=2 or gs[0]%2==gs[1]%2:break
            links.add(tuple(sorted(x//2 for x in gs)))
        else:
            ends=[x for pair in links for x in pair]
            if len(ends)==len(set(ends)):return pin,sorted(links),[]
        item=(len(remaining),pin,[a for a,_,_ in remaining])
        if best is None or item<best:best=item
    return best[1],[],best[2]

def generate(m):
    for edges,aut in skeletons(m):
        deg=Counter(x for e in edges for x in e)
        mandatory={x for x in range(m) if deg[x]==1}
        for arcs,sym in orientations(edges,aut):
            seen=set()
            for key in it.combinations_with_replacement(range(2*m),5):
                if not mandatory.issubset({x//2 for x in key}) or key in seen:continue
                for p,rev in sym:seen.add(tuple(sorted(2*p[x//2]+(x%2^rev) for x in key)))
                pin,links,res=classify(key,arcs)
                yield [m+5,arcs,key,pin,links,res]
if __name__=='__main__':
    with Path('configurations.jsonl').open('w') as out:
        for m in (5,6):
            counts=Counter()
            for row in generate(m):
                print(json.dumps(row,separators=(',',':')),file=out)
                counts['residual' if row[-1] else 'matching' if row[-2] else 'anchor']+=1
            print(m+5,counts,flush=True)
