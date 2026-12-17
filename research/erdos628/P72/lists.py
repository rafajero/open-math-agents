"""Independent 2 by 2 transversal checks. All 7 lists per vertex."""
from itertools import product
import json
from pathlib import Path
D={i:[k for k in range(3) if i>>k&1] for i in range(1,8)}
hist=[0]*3
for e in range(16):
 for v in product(D,repeat=4):
  a,b,c,d=(D[i] for i in v)
  H=set()
  for m in product(a,b):
   H.add(sum(1<<y for y,L in enumerate((c,d)) if set(L)<={m[x] for x in [0,1] if e>>(2*x+y)&1}))
  optimum=min(h.bit_count() for h in H)
  bad=set()
  for mask in range(4):
   works=any(all(any(all(not(e>>(2*x+y)&1) or not(mask>>y&1) or z!=q[y] for y in [0,1]) for z in L) for x,L in enumerate((a,b))) for q in product(c,d))
   assert works==any(not(mask&h) for h in H)
   if not works:bad.add(mask)
  M=[x for x in bad if all(x==y or x&y!=y for y in bad)]
  assert optimum==min(bm.bit_count() for bm in range(4) if all(bm&t for t in M))
  hist[optimum]+=1
assert sum(hist)==16*7**4
print(hist)
Path('lists.json').write_text(json.dumps(dict(name='lists2x2',histogram=hist,total=sum(hist))))
