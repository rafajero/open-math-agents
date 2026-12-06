"""Connected complement: compute the palettes of all marked seven-vertex forests."""
from itertools import combinations, permutations, product
from collections import Counter
from functools import reduce
from operator import and_
from pathlib import Path
import csv,sys
from census107 import actions,mask,cost
def pal(x,y):return (y-x)%7 in (1,2,4)
def rep(v):return min(p[v] for p in actions)
def palettes():
    shapes=Path(__file__).resolve().parents[1]/'103/forests.tsv'
    reps=[s for s in range(128) if rep(s)==s]
    profiles=Counter(); examples={}; grouped=Counter();total=0
    perms=list(permutations(range(7)))
    for arcs,original,_ in list(csv.reader(shapes.open(),delimiter='\t'))[1:]:
        es=[tuple(map(int,edge.split('>'))) for edge in arcs.split()]
        valid=[p for p in perms if all(pal(p[a],p[b]) for a,b in es)]
        assert bool(valid)==bool(original.strip())
        if not valid:continue
        parts=[{i} for i in range(7)]
        for a,b in es:
            u=next(h for h in parts if a in h);v=next(h for h in parts if b in h)
            assert u is not v
            parts.remove(v);u.update(v)
        if sum(len(u)==1 for u in parts)>2:continue
        for ports in product(*parts):
            leaf=sum(not any(a==v for a,b in es) and (v in ports)+sum(b==v for a,b in es)==1 for v in range(7))
            if leaf>2:continue
            obtainable={mask(p[x] for x in ports) for p in valid}
            good=tuple(s for s in reps if any(z&s==z for z in obtainable))
            profiles[good]+=1;examples.setdefault(good,(arcs,ports))
            grouped[len(ports)]+=1;total+=1
    print('labelled port markings of the representatives',total,'by component count',sorted(grouped.items()),'distinct palettes',len(profiles))
    return profiles,examples
def adaptive(extra):
    # For each possible set of four boundary colors and each placement of
    # their outside origins in exceptional slots, try all Paley automorphisms.
    # Constraints from Q impose nothing, and any shorter list pads to four.
    assert len(extra)>0
    for ports in combinations(range(7),4):
        for assigned in product(extra,repeat=4):
            if not any(all(s>>((a*v+b)%7)&1 for v,s in zip(ports,assigned)) for a in (1,2,4) for b in range(7)):
                return False
    return True
def check(folder):
    shapes,examples=palettes()
    repcache=[rep(v) for v in range(128)]
    for t in range(8,12):
        counts=Counter()
        for line in list((folder/f't{t}.tsv').open())[1:]:
            g=tuple(map(int,line.split()[0].split(',')))
            common={repcache[reduce(and_,extra)] for extra in combinations(g,t-7)}
            failures=[pt for pt in shapes if not common.intersection(pt)]
            if failures:
                extra=sorted(g,key=cost)[:t-7]
                assert adaptive(extra),(g,failures)
            counts['adaptive' if failures else 'common']+=1
        print('connected complement',t,dict(counts),flush=True)
if __name__=='__main__':check(Path(sys.argv[1]))
