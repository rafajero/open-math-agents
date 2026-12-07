"""Produce an admissible tree and host escaping the sufficient incidence and degree tests."""
from itertools import permutations, product
import json
from pathlib import Path

def near_regular():
    arcs = {(i, (i+j) % 20) for i in range(20) for j in range(1, 10)}
    arcs.update((i,i+10) for i in range(10))
    for x in range(10,20):
        for y in range(10):
            mids = [z for z in range(20) if (x,z) in arcs and (z,y) in arcs]
            if len(mids) >= 3:
                for z in mids[:3]:
                    for a,b in [(x,z),(z,y)]:
                        arcs.remove((a,b))
                        arcs.add((b,a))
                return arcs

def embedding(edges,host):
    nbrs = {x:{b for a,b in edges if a==x}|{a for a,b in edges if b==x} for x in range(11)}
    def grow(f):
        if len(f)==11:
            return f
        x=max(set(nbrs)-f.keys(),key=lambda x:(len(nbrs[x]&f.keys()),len(nbrs[x]),-x))
        for v in range(20):
            if v in f.values():
                continue
            if all(((v,f[y]) if (x,y) in edges else (f[y],v)) in host for y in nbrs[x]&f.keys()):
                result=grow({**f,x:v})
                if result is not None:
                    return result
    return grow({})

def example(profile,host):
    for path in permutations(range(5)):
        if 4 in (path[0],path[-1]):continue
        for dirs in product([0,1],repeat=4):
            edges=[(x,y) if b else (y,x) for x,y,b in zip(path,path[1:],dirs)]
            if any((v==y if t[1] else v==x) for v,t in enumerate(profile) for x,y in edges):
                continue
            l=5
            for v,ps in enumerate(profile):
                for b,w in enumerate(ps):
                    for _ in range(w):
                        edges.append((v,l) if b else (l,v));l+=1
            assert len(edges)==10 and sum(sum(v in e for e in edges)==1 for v in range(11))==6
            f=embedding(edges,host);assert f and len(set(f.values()))==11 and all((f[x],f[y]) in host for x,y in edges)
            return {'profile':profile,'tree':edges,'embedding':[f[i] for i in range(11)]}
    raise AssertionError(profile)

if __name__=='__main__':
    root=Path(__file__).parent
    host=near_regular()
    assert all(((x,y) in host)^((y,x) in host) for x in range(20) for y in range(x))
    assert min(sum((x,y) in host for y in range(20)) for x in range(20))==6
    assert min(sum((y,x) in host for y in range(20)) for x in range(20))==6
    rows=[example(p,host) for p in json.loads((root/'mixed.json').read_text())]
    (root/'examples.json').write_text(json.dumps({'host':sorted(host),'examples':rows}))
