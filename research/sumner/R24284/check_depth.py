"""One representative for each symmetry class in the regular hub tree."""
from itertools import combinations,product
from pathlib import Path
import json
shape=(4,3,3)
hubs=[p for d in range(4) for p in product(*(range(v) for v in shape[:d]))]
def lca(p,q):
    return next((i for i,(x,y) in enumerate(zip(p,q)) if x!=y),min(len(p),len(q)))
def orbit(p,q):
    return len(p),len(q),lca(p,q)
def size(p):
    return sum(7 for q in hubs if q[:len(p)]==p)
n=7*len(hubs)-1
assert n==370
rows=[]
# After removing hubs with their leaves, a downward branch of w hubs
# has 7w vertices including its connecting source. An incident edge
# with both endpoints removed leaves a single isolated source.
for o,(p,q) in {orbit(p,q):(p,q) for p,q in combinations(hubs,2)}.items():
    live=set(hubs)-{p,q}
    sizes=[]
    while live:
        work=[live.pop()]
        group=set(work)
        while work:
            t=work.pop()
            for r in list(live):
                if (r and r[:-1]==t) or (t and t[:-1]==r):
                    live.remove(r)
                    group.add(r)
                    work.append(r)
        sizes.append(6*len(group)+sum(t in group or t[:-1] in group for t in hubs if t))
    if q[:-1]==p: sizes.append(1)
    sizes.sort(reverse=True)
    assert sum(sizes)==n-12
    fail=[s for s in sizes if sum(v for v in sizes if v>=s)+max(s-2,0)>n-1]
    assert fail,(p,q,sizes)
    rows.append(dict(key='pair'+str(o),data=dict(orbit=o,sizes=sizes,failing_size=min(fail)),result='capacity failed'))
for o,(p,q) in {orbit(p,q):(p,q) for p in hubs for q in hubs if q}.items():
    def below(t): return size(t)-2*(p[:len(t)]==t)
    # q identifies the edge from its parent a. The two sides lose the source.
    a=q[:-1]
    down=below(q)-1
    up=n-3-down
    for z,b,c in [(q,up,down),(a,down,up)]:
        pieces=[below(t) for t in hubs if t and t[:-1]==z and t!=q]+[1]*(5-2*(p==z))
        if z==a and a: pieces.append(n-1-below(a))
        assert sum(pieces)==c-1,(p,q,z,pieces,c)
        d=c-max(pieces)
        assert d>b or b+d>c+1,(p,q,z,b,c,d)
        rows.append(dict(key='cut'+str(o)+str(len(z)),data=dict(orbit=o,depth=len(z),b=b,c=c,d=d),result='cut fails'))
Path(__file__).with_name('depth_rows.json').write_text(json.dumps(rows,indent=1)+'\n')
print(len(rows),sum(r['key'].startswith('pair') for r in rows))
