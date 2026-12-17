"""P77. Exhaustion of reduced tests; no claim that the full branch is realized."""
from itertools import combinations as pairs,product
import json
from collections import Counter
q=list(map(set,[(0,3,6),(1,3,6),(2,3,6),(1,4,6),(2,4,6),(0,5,6)]))
r=list(map(set,[(0,1,2),(0,1,4),(0,2,4),(1,3,4),(2,3,4),(0,1,2,3)]))
U=set(range(7,14)); X=set(range(7))
h,b,u=14,15,16
W=set(range(17))
A=[{j+7 for j in a}|{h}|({12,13} if i<5 else set()) for i,a in enumerate(r)]
N=[set() for _ in W]
def join(x,y):
 assert x!=y
 N[x].add(y);N[y].add(x)
for t,a in zip(q,A):
 for x,y in pairs(t,2):join(x,y)
 for x,y in product(t,a):join(x,y)
for x,y in pairs([h,b,u],2):join(x,y)
join(b,6)
def common(t):return W.intersection(*(N[x] for x in t))
def proper(d,g):return all(g[x]!=g[y] for x in d for y in d&N[x])
def stable(t):return not any(t&N[x] for x in t)
def tri(t):return all(y in N[x] for x,y in pairs(t,2))
ts=[set(v) for v in pairs(W,3) if tri(v)]
assert not any(tri(t) for t in pairs(W,5)) and all(common(t)==a and stable(a) for t,a in zip(q,A))
assert proper(W,[0,0,0,1,1,1,2,3,3,3,3,3,3,3,3,0,1])
assert all(common(t)&{h,b}=={h} for t in q)
assert all(not (N[t]&U) for t in (b,u))
need=sum(len(t-v) for t in q for v in q);top=(6-7)*24+12*7
assert (need,top,top-need)==(46,60,14)
single=[]
for z in sorted(U):
 candidates=[d for k in range(8) for d in map(set,pairs(X,k)) if stable(d) and not d&N[z] and all(len(d&t)==int(z not in a) for t,a in zip(q,A))]
 assert len(candidates)==1 and len(candidates[0])==1
 single.append(next(iter(candidates[0])))
assert single==[4,2,1,3,0,5,5]
tests=Counter();weak=Counter()
for i,(t,a) in enumerate(zip(q,A)):
 for z in ([12,13] if i<5 else [None]):
  F=a-({25-z} if z else set())
  assert common(F)==t
  d=W-t
  g={x:h for x in W}
  for x in F-{h}:g[x]=g[single[x-7]]=x
  g[b],g[u]=sorted(F-{h})[:2]
  assert proper(d,g) and set(g[x] for x in d)==F
  tests['witness']+=1
  for k in range(6):
   for B in map(set,pairs(F,k)):
    assert not B&{g[v] for v in common(B)-t}
    tests['subset_cost']+=1
  for T in ts:
   assert len(T-t)<=len(F-common(T))
   tests['all_triangles']+=1
  for B in map(set,pairs(F-{h},3)):
   assert stable(B) and B<=a
   for o in [b,u]:
    for y,j in product(range(3),[3,4]):
     assert not B<=N[o] # contact would require adjacency to the endpoint
     tests['silent_mixed']+=1
    for T in ts:
     assert len((B|{h})&common(T))<=2+len(T&t)
     if B<=common(T):assert t&T
     tests['pruned']+=1
  for x in F-{h}:
   if not N[x]&{v for v in d if g[v]==h}:
    v=g.copy();v[x]=h
    assert proper(d,v) and g[single[x-7]]!=v[x]
    weak['isolated_swap']+=1
  for y,v in product(t,a):weak['face_'+str(len(common(t-{y}|{v})))] +=1
for mask in product([12,13],repeat=5):
 for i in range(6):
  F=A[i]-({25-mask[i]} if i<5 else set())
  for T,a in zip(q,A):
   assert len(T-q[i])==len(F-a)
   tests['tight']+=1
# Cross-check the complete finite scalar price range and the 6-13 order bound.
for p,s,g in product(range(1,60),range(21),range(15)):
 g+=s+5
 f=lambda a:(a-p)*(a-p-1)+a*(g-a)
 assert f(s)+f(s+5)>=5*p-1
 assert (f(s)+f(s+5)==5*p-1)==(s==p-3 and g==s+5)
 tests['price']+=1
print(json.dumps(dict(mapping=single,triangles=len(ts),tests=tests,weak=weak,top=top,need=need),indent=2))
