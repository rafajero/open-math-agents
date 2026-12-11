"""One fixed oriented tree. Check every pair and every cut opportunity by the
largest-component formula. Tests certify tree parameters, not host embeddings."""
import itertools
import json
from pathlib import Path

k, ell = 4, 3
hubs = ['h']
arcs = set()
forks = {}
for i in range(k):
    g = f'g{i}'
    hubs.append(g)
    forks[f'u{i}'] = ('h', g)
    for j in range(ell):
        t = f't{i}_{j}'
        hubs.append(t)
        forks[f's{i}_{j}'] = (g, t)
for u, ends in forks.items():
    arcs.update((u,x) for x in ends)
leaves = {p: {f'{p}_L{i}' for i in range(5)} for p in hubs}
arcs.update((p,l) for p in hubs for l in leaves[p])
V = {x for arc in arcs for x in arc}
adj = {x:set() for x in V}
for x,y in arcs:
    adj[x].add(y)
    adj[y].add(x)

def components(allowed):
    todo = set(allowed)
    while todo:
        seed = todo.pop()
        found = {seed}
        stack = [seed]
        while stack:
            new = adj[stack.pop()] & todo
            todo -= new
            found |= new
            stack.extend(new)
        yield found

def fits(sizes, room):
    return all(sum(t for t in sizes if t>=s) + max(s-2,0)<=room for s in sizes)

n = len(V)
assert n==118 and len(arcs)==n-1 and len(list(components(V)))==1
assert all(len(adj[x])==1 for a in leaves.values() for x in a)
assert set(forks)==V-{b for a,b in arcs} and len(forks)>4
assert n+4<=3*sum(map(len,leaves.values())) and n-85>=5
rows=[]
for p,r in itertools.combinations(hubs,2):
    sizes = sorted((len(a) for a in components(V-{p,r}-leaves[p]-leaves[r])),reverse=True)
    assert sum(sizes)==n-12 and sizes[0]>13
    ok=fits(sizes,n-1)
    rows.append(dict(key=f'pair-{p}-{r}',data=dict(p=p,r=r,sizes=sizes,ordered=ok),result='fits' if ok else 'capacity failed'))
assert rows[0]['data']['sizes']==[28,28,28,7,7,7,1] and rows[0]['data']['ordered']
# Interchanging leaves of one hub is an automorphism preserving all directed arcs.
for p in hubs:
    deleted=set(sorted(leaves[p])[:2])
    for u,ends in forks.items():
        parts=list(components(V-deleted-{u}))
        assert len(parts)==2
        for z in ends:
            C=next(a for a in parts if z in a)
            c=len(C)
            b=n-3-c
            d=c-max(len(a) for a in components(C-{z}))
            assert d>b or b+d>c+1
            rows.append(dict(key=f'cut-{p}-{u}-{z}',data=dict(p=p,u=u,z=z,b=b,c=c,d=d),result='cut fails'))
Path(__file__).with_name('branch_rows.json').write_text(json.dumps(rows,ensure_ascii=False,indent=1)+'\n')
print(n,len(rows),sum(r['result']=='fits' for r in rows))
