from verify_profiles import read
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
exec(open('crosscheck.py').read().split('seen=set()')[0])
def audit(n,r,q):
  X=set.union(*q)
  F=[{j for j,m in enumerate(r+(31,31)) if m>>i&1} for i in range(n)]
  support=[{i for i,S in enumerate(F) if z in S} for z in range(len(r)+2)]
  V=[set.union(*(q[i] for i in I)) for I in support]
  out=Counter()
  for i,j in combinations(range(n),2):
    A,B=q[i]-q[j],q[j]-q[i]
    c=len(q[i]&q[j])
    out['pairs'+str(c)]+=1
    forced=F[i]|F[j]
    # Eligibility: adjacent to one whole half, or all cross-obstructions
    # excluded by strip alignment. Z has to be independent.
    safe={z for z,N in enumerate(V) if A<=N or B<=N or
         all(a//16==b//16 for a in A-N for b in B-N)}
    assert forced<=safe
    # independently of any missing edges, if z has forced
    # adjacency to every vertex of a triangle, it occurs there
    out['badExtra']+=any(q[y]<=N and z not in F[y] for z,N in enumerate(V) for y in range(n))
    dis=all(support[a]&support[b] for a,b in combinations(range(len(V)),2))
    if dis and len(safe)==len(V):out['all'+str(c)]+=1
    # universal deletion of columns in F[i] or F[j] can use f for
    # F[j], g for F[i] (cross edges require a separate check).
    if all(support[a]&support[b] for a in F[i]-F[j] for b in F[j]-F[i]):out['two'+str(c)]+=1
    out['worst'+str(c)]+=int(len(safe)!=len(V))
    if c==1:out['cross']+=1
  return out
H={n:Counter() for n in range(6,12)};six=set()
for l in open('ok'):
 n,r,q,_=read(l);z=audit(n,r,q)
 H[n].update(z);H[n]['rows']+=1
 if n==6:
  _,r,c=key(l);six.add((canonical(n,r,c),tuple(sorted(z.items()))))
print(H)
print('six',len(six),[dict(a[1]) for a in sorted(six)])
json.dump({'orders':H,'six':sorted(six)},open('scan.json','w'),indent=2)
