# Alternative test assigning a colour to each outside coordinate.
from collections import Counter
from itertools import combinations,permutations
import json
def ok(Q,R,i):
 src=Q[i]; pool=set.union(*Q)-src
 opt={v:set(R[i]) for v in pool}
 nb={v:set() for v in pool}
 for a,b in zip(Q,R):
  for v in a-src:
   opt[v]-=b
   nb[v]|=a-src-{v}
 def dfs():
  if not opt:return True
  v=min(opt,key=lambda w:len(opt[w]));o=opt.pop(v)
  for c in o:
   zz=[u for u in nb[v] if u in opt and c in opt[u]]
   for u in zz:opt[u].remove(c)
   if dfs():return True
   for u in zz:opt[u].add(c)
  opt[v]=o
  return False
 return dfs()
def key(line):
 t=list(map(int,line.split()));n,m=t[:2];s=m+2;cols=[]
 for j in range(3):
  k=t[s];cols+=t[s+1:s+1+k];s+=k+1
 return n,tuple(t[2:m+2]),tuple(sorted(cols))
def canonical(n,r,c):
 def perm(a,p):return tuple(sorted(sum(1<<p[i] for i in range(n) if x>>i&1) for x in a))
 return min((perm(r,p),perm(c,p)) for e in permutations(range(5,n)) for w in permutations(range(5)) for p in [w+e])
seen=set();keep=set();types=set();hist=Counter()
for l in open('leaves'):
 k=key(l)
 if k in seen:continue
 seen.add(k);n,r,c=k
 X=[{v for v,b in enumerate(c) if b>>i&1} for i in range(n)]
 F=[{j for j,b in enumerate(r+(31,)) if b>>i&1} for i in range(n)]
 assert all(len(a)==3 for a in X) and all(len(b)==4 for b in F)
 assert all(len(X[i]-X[j])==len(F[i]-F[j]) for i in range(n) for j in range(n))
 if all(ok(X,F,i) for i in range(n)):
  keep.add(k);hist[n]+=1
  if n<=7:types.add((n,canonical(n,r,c)))
assert keep==set(map(key,open('ok')))
print(json.dumps(dict(total=len(seen),survivors=len(keep),counts=hist,types=sorted(types)),indent=2))
