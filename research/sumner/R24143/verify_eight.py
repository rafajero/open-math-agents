"""Verify the official input, the fixed-copy Hall deficit, modules, and a repair.
Input is a tournament encoded by one outgoing-neighbor bitmask per vertex.
Only the Python standard library is needed.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json


def verify(rows):
    n = 13
    host = range(2 * n - 2)
    k = 8
    core = tuple(range(5))
    frame = [(0, 1), (2, 1), (2, 3), (4, 3)]
    key = [(0, True)] * 2 + [(4, True)] * 2 + [(1, False)] * 2 + [(3, False)] * 2
    tree = frame + [(p, 5+i) if sign else (5+i, p) for i, (p, sign) in enumerate(key)]
    def edge(x,y): return bool((rows[x] >> y) & 1)
    assert len(rows) == len(host) and all(0 <= x < 1 << len(host) for x in rows)
    assert all(not edge(x,x) for x in host)
    assert all(edge(x,y) != edge(y,x) for x,y in combinations(host,2))
    degree = [x.bit_count() for x in rows]
    semi = min(min(d, len(host)-1-d) for d in degree)
    assert semi >= n-5 and any(d+4 < n or n+1 < d for d in degree)
    exceptional = sum(d not in (n-2,n-1) for d in degree)
    assert exceptional >= k and any(d not in (n-2,n-1) for d in degree)
    assert degree[0] >= n-1 and n >= 10
    def reaches(vertices, arc):
        reached = {min(vertices)}
        while True:
            step = {v for v in vertices if any(arc(u,v) for u in reached)}
            if step <= reached:
                return reached == vertices
            reached.update(step)
    for dropped in [None,*host]:
        remaining = set(host) - {dropped}
        assert reaches(remaining, edge) and reaches(remaining, lambda a,b: edge(b,a))
    assert len(tree) == n-1 and len(set(tree)) == len(tree) and all(x!=y for x,y in tree)
    assert reaches(set(range(n)),lambda a,b: (a,b) in tree or (b,a) in tree)
    outd, ind = Counter(a for a,b in tree), Counter(b for a,b in tree)
    assert [x for x in range(n) if outd[x]+ind[x]==1] == list(range(5,n))
    assert all(ind[p]!=1 and outd[p]!=1 for p in core)
    assert len(core)>4 and k>4 and n+4<=3*k and n-k>=5
    weights=Counter(key)
    assert max(max(weights[p,True],weights[p,False]) +
               sum(min(weights[q,True],weights[q,False]) for q in core if q!=p) for p in core)==2
    assert max(weights.values()) > 1 and all(edge(a,b) for a,b in frame)
    # The smallest module containing a pair must contain every splitter of
    # that pair, and then every splitter of the enlarged set.
    pairs = 0
    for a,b in combinations(host,2):
        block = {a,b}
        while True:
            extra = {v for v in set(host)-block if len({edge(v,u) for u in block})>1}
            if not extra: break
            block.update(extra)
        assert block == set(host)
        pairs += 1
    def choices(image):
        return [{z for z in set(host)-set(image) if edge(image[p],z)==sign} for p,sign in key]
    def hall(image):
        A=choices(image)
        delta=0
        bad=[]
        for mask in range(1<<k):
            I=[i for i in range(k) if mask>>i&1]
            neighbors=set().union(*(A[i] for i in I))
            loss=len(I)-len(neighbors)
            delta=max(delta,loss)
            if loss>0: bad.append((I,sorted(neighbors)))
        return delta,bad
    initial,bad=hall(core)
    assert initial==1 and any(I==list(range(2,8)) and U==list(range(5,10)) for I,U in bad)
    def match(A,i=0,taken=frozenset()):
        if i==len(A):return []
        for z in sorted(A[i]-taken):
            rest=match(A,i+1,taken|{z})
            if rest is not None:return [z,*rest]
        return None
    trials,repairs,witness=0,0,None
    for p in core:
        for z in sorted(set(host)-set(core)):
            f=list(core); f[p]=z
            if not all(edge(f[a],f[b]) for a,b in frame):continue
            trials+=1
            leaves=match(choices(f))
            if leaves is None:continue
            repairs+=1
            if witness is None and p!=0:
                g=f+leaves
                assert len(set(g))==n and all(edge(g[a],g[b]) for a,b in tree)
                assert hall(f)[0]==0
                witness=g
    assert witness is not None
    return dict(n=n, leaves=k, semidegree=semi, degrees=degree, exceptional=exceptional,
                deletions_checked=len(host)+1, module_pair_closures=pairs, subsets=1<<k,
                old_deficit=initial, deficient_sets=bad, legal_single_replacements=trials,
                successful_replacements=repairs, embedding=witness)


if __name__=='__main__':
    rows=json.loads(Path(__file__).with_name('eight.json').read_text())['rows']
    print(json.dumps(verify(rows),indent=2))
