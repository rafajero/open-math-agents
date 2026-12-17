from verify_profiles import read
from collections import Counter,defaultdict
from itertools import combinations
import json
def check(q,f):
 X=set.union(*q);U=set.union(*f)
 N={v:set.union(*(t for t in q if v in t))-{v} for v in X}
 S={b:{i for i,a in enumerate(f) if b in a} for b in U}
 Z={b:set.union(*(q[i] for i in s)) for b,s in S.items()}
 c=Counter()
 for i,t in enumerate(q):
  for b in f[i]:
   missing=set(range(len(q)))-S[b]
   tips=t&set.union(set(),*(q[j] for j in missing))
   if not tips:continue
   def escapes(T):
    return not any(not N[v]&T for v in X-t) and not any(not (S[b]&S[d] or Z[d]&T) for d in U)
   c['full']+=escapes(t)
   for x in tips:c['single']+=escapes({x})
 return c
H=defaultdict(Counter)
for line in open('ok'):
 n,r,q,st=read(line)
 f=[{j for j,m in enumerate(r+(31,31)) if (m>>i)&1} for i in range(n)]
 H[n].update(check(q,f))
exec(open('stress.py').read().split('N=[')[0])
e=check(q,[a-{h} for a in A])
print(H,e)
json.dump(dict(by_order=H,example=e),open('external.json','w'),indent=2)
