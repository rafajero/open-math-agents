"""Two finite controls for relaxing the assumptions. Vertices are integers."""
from itertools import combinations,product
import json
def adj(v,w):
 return v!=w and (min(v,w)<2 or abs(v-w) in (1,10))
A=set(range(2,12,2))
B=set(range(13))
def colourings(X,k):
 # 0 and 1 universal, their labels can be fixed.
 p=sorted(X-{0,1})
 for vals in product(range(2,k),repeat=len(p)):
  g={0:0,1:1,**dict(zip(p,vals))}
  if all(g[i]!=g[j] or not adj(i,j) for i,j in combinations(X,2)):yield g
assert not list(colourings(B,4)) and next(colourings(B,5))
assert all(not adj(v,w) for v,w in combinations(A,2))
assert all(len(list(colourings(B-{z},4)))==2 for z in A)
# A minimal set is the same for five leaves in the relaxed rank test.
# Add a vertex d adjacent to all of B. Only d is allowed as a candidate.
# C contains a K5 (0,1,11,12,d), and R has rank 6, violating the root test.
edges=[(0,1),(0,2),(1,2),(0,3),(0,4),(3,4)]
def rank(E):
 for k in range(1,5):
  if any(all(c[v]!=c[w] for v,w in E) for c in product(range(k),repeat=5)):return k
seq=[rank([e for e in edges if e not in s]) for s in ([],[(0,1)],[(0,3)],[(0,1),(0,3)])]
assert seq==[3,3,3,2]
json.dump(dict(shared=sorted(A),single_vs_joint=seq),open('adversary.json','w'))
