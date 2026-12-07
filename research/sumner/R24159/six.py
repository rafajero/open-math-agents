from pathlib import Path
import sys,itertools,json
from collections import Counter
from functools import lru_cache
p=Path(__file__).resolve().parent
for n in (53,54,56,58):sys.path.insert(0,str(p.parent/f'R241{n}'))
from census import skeletons,orientations
from search import bounds,options
from screen import forest,neighbors,sides
@lru_cache(None)
def forced(bad):
    a={0}
    for _ in range(20):a={x+y for x in a for y in bad}
    return 190 not in a
def run():
 tally=Counter()
 with (p/'cases.jsonl').open('w') as out:
  for sk,aut in skeletons(5):
   ends={i for i in range(5) if sum(i in e for e in sk)==1}
   for arcs,sym in orientations(sk,aut):
    seen=set()
    for k in itertools.combinations_with_replacement(range(10),6):
     if k in seen or not ends<={x//2 for x in k}:continue
     seen.update(tuple(sorted(2*q[x//2]+(x%2^b) for x in k)) for q,b in sym)
     E=set(arcs)|{(t//2,5+j) if t%2 else (5+j,t//2) for j,t in enumerate(k)}; V=set(range(11))
     g=neighbors(V,E);covers={}
     for x in sorted(range(5),key=lambda i:-sum(t//2==i for t in k)):
      w=sides(g,x);fs=[bounds.get(forest([v for v in w if w[v]==b],[e for e in E if all(w.get(v)==b for v in e)]),(100,None)) for b in (0,1)]
      for d in range(max(5,fs[1][0]),min(15,20-fs[0][0])):covers.setdefault(d,[x,fs[0][1],fs[1][1]])
     bad=tuple(sorted(set(range(5,15))-covers.keys()))
     if not (5 in bad or 14 in bad) or forced(bad):kind='pivot';cert=None
     elif bad==(5,14):
      cert=options(V,E);kind=cert[0]
     else:kind='residual';cert=None
     print(json.dumps([arcs,k,covers,bad,kind,cert],separators=(',',':')),file=out)
     tally[kind]+=1
 print(tally)
if __name__=='__main__':run()
