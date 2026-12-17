from verify_profiles import read
from itertools import combinations
from collections import Counter
from json import dump
from pathlib import Path
O=Counter();H=Counter();W=Counter();K=Counter();B=Counter();four=set()
exec(open('crosscheck.py').read().split('seen=set()')[0])
for line in open('ok'):
 n,r,q,strips=read(line)
 O[n]+=1
 rr=r+(31,31)
 f=[{j for j,m in enumerate(rr) if (m>>i)&1} for i in range(n)]
 g=[{j for j,p in enumerate(q) if p&t} for t in q]
 near={v:set.union(*(t for t in q if v in t))-{v} for v in set.union(*q)}
 h=w=k=b=0
 for i,t in enumerate(q):
  for j in f[i]:
   missing={a for a in range(n) if j not in f[a]}
   if g[i]&missing:
    h+=1
   if any(all(near[v]&t for v in q[a]-t) for a in missing):
    w+=1
   b+=1
  k+=len(f[i]) 
 H[n]+=h; W[n]+=w; K[n]+=k;B[n]+=int(w==k)
 if n==6:
  _,r,c=key(line);four.add((canonical(n,r,c),h,w,k))
print(O,H,W,K,B)
print([(h,w,k) for _,h,w,k in four])
dump(dict(profiles=O,overlap=H,blocked=W,total=K,allBlocked=B,six=sorted(four)),open('transfer.json','w'),indent=2)
