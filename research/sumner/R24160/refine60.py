from screen60 import *
from generate56 import rows as fs,graphs,decode
from rows56 import raw
from polar import lowhigh
from refine import tree
from collections import defaultdict
from verify import freeze
from certificates import rule
from hosts import bands
old=p.parent/'R24159';s=(old/'emit.py').read_text()
env=dict(p=old,rows=fs,graphs=graphs,raw=raw,Counter=Counter,freeze=freeze,bound=bound,rule=rule,decode=decode,defaultdict=defaultdict,branches=branches,tree=tree,lowhigh=lowhigh,json=json)
exec(s[s.index('base=len(rows)'):s.index('header=')],env)
previous={freeze(F):h for _,F,h,*_ in fs}
def bad(pairs):return tuple(sorted(U-{d for l,r in pairs for d in range(max(4,r),min(16,20-l))}))
counts=Counter();gaps=Counter()
with (p/'previous.jsonl').open('w') as out:
 for e,k,a,b,full,bb,h,kind in map(json.loads,open(p/'degrees.jsonl')):
  m=11-len(k);E=list(map(tuple,e))+[(t//2,m+j) if t%2 else (m+j,t//2) for j,t in enumerate(k)]
  fsides=[branches(x,V,E) for x in V]
  orig=[tuple(previous.get(f,100) for f in f2) for f2 in fsides]
  avoid=bad(orig);state='covered' if H(avoid) is None else 'refine'
  one=[d for d in avoid if any(max(l+d-19,r-d)==1 for l,r in orig)]
  # Track candidate repairs independently of their success.
  if state=='refine':
   for d in one:
    for side,(l,r) in zip(fsides,orig):
     if max(l+d-19,r-d)==1:
      for f,margin in zip(side,[l+d-19,r-d]):
       if margin==1:gaps[f]+=1
  counts[len(k),state]+=1
  print(json.dumps([e,k,orig,avoid,H(avoid),one,state],separators=(',',':')),file=out)
(p/'one-short.json').write_text(json.dumps(gaps.most_common(),separators=(',',':')))
print(counts,len(gaps),sum(gaps.values()))
