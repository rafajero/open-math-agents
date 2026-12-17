from collections import Counter
import json
from verify_profiles import read
assert open('independent.log').read().strip()=='10682 checked'
tab={n:Counter() for n in range(6,12)}
for l,c in zip(open('ok'),open('charges'),strict=True):
 n,r,q,_=read(l)
 k,b,*v=map(int,c.split())
 assert k==n and len(v)==n
 F=[{j for j,w in enumerate(r+(31,)) if w>>i&1} for i in range(n)]
 assert all(v[i] in f and len(f)==4 for i,f in enumerate(F))
 def cost(i,j):
  L=F[i]&F[j]
  assert len(L)==1+len(q[i]&q[j])
  return bool((v[i] in L or v[j] in L) and (v[i]!=v[j] or len(L)>1))
 assert b==sum(cost(i,j) for i in range(n) for j in range(i))
 tab[n][b]+=1
R=dict(histogram=tab,uniform={n:min(min(t),n-1) for n,t in tab.items()})
print(R['uniform'])
json.dump(R,open('counts.json','w'),indent=2)
