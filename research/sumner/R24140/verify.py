"""Check fixed core embeddings of seven-leaf trees on 14 vertices."""
from itertools import combinations
from pathlib import Path
import json

def subsets(items):
    for size in range(1,len(items)+1):
        yield from combinations(items,size)

def verify(ex):
    rows = ex['rows']
    m = ex['minority']
    core = list(range(7))
    host = set(range(26))
    free = host - set(core)
    adj = lambda x,y: bool(rows[x] >> y & 1)
    assert len(rows)==26 and all(0<=row<2**26 for row in rows)
    assert all(not adj(x,x) for x in host)
    assert all(adj(x,y)!=adj(y,x) for x,y in combinations(host,2))
    assert min(min(row.bit_count(),25-row.bit_count()) for row in rows)>=9
    # Orient the six core path edges in their host directions, then attach
    # one leaf to each core vertex. The identity embeds this oriented core.
    tree_arcs = [(x,x+1) if adj(x,x+1) else (x+1,x) for x in core[:-1]]
    tree_arcs += [(x,7+x) if x<m else (7+x,x) for x in core]
    assert [sum(w in arc for arc in tree_arcs) for w in range(14)].count(1)==7
    candidates = [{y for y in free if adj(x,y)==(x<m)} for x in core]
    for x in ex['pins']:
        assert (rows[x].bit_count() if x<m else 25-rows[x].bit_count())>=13
        assert len(candidates[x])>=7
    bad = [s for s in subsets(core) if len(set.union(*(candidates[x] for x in s)))<len(s)]
    assert bad==[tuple(ex['witness'])]
    s=bad[0]
    if len(ex['pins'])==2:
        triple=next(set(x for x in s if (x<m)==side) for side in (True,False)
                    if sum((x<m)==side for x in s)==3)
        assert all(sum(adj(x,y) for y in triple)==1 for x in triple)
        assert all(len({adj(z,x) for x in triple})==1 for z in host-triple)
    return m, len(ex['pins']),len(s),len(set.union(*(candidates[x] for x in s)))

if __name__=='__main__':
    exs=json.loads(Path(__file__).with_name('examples.json').read_text())
    for ex in exs: print(verify(ex))
