from itertools import combinations,permutations,product,combinations_with_replacement
from functools import lru_cache
from collections import Counter,defaultdict
def parts(n,k=0):
 if not n:yield ();return
 for i in range(k+1):
  for w in parts(n-1,max(k,i+1)):yield (i,)+w
def masks(q):
 return [sum(1<<j for j,r in enumerate(q) if v in r) for v in set().union(*q)]
def bits(x):return [i for i in range(x.bit_length()) if x>>i&1]
def rows(r,n):
 return [set(i for i,v in enumerate(r) if v>>j&1) for j in range(n)]
def ext(r,n,k):
 # create next row, up to symmetries among identical columns
 for w in combinations(range(len(r)+k),k):
  if any(i and i-1 not in w and (r+(0,)*k)[i]==(r+(0,)*k)[i-1] for i in w):continue
  if any(i<len(r) and r[i].bit_count()>=4 for i in w):continue
  yield tuple(sorted(v+(1<<n if i in w else 0) for i,v in enumerate(r+(0,)*k) if v or i in w))
def core():
 S={()}
 for i in range(5):
  perms=[tuple(sum(1<<p[k] for k in bits(j)) for j in range(1<<(i+1))) for p in permutations(range(i+1))]
  nxt=set()
  for r in S:
   for v in ext(r,i,3):
    a=rows(v,i+1)
    if a[-1] in a[:-1]:continue
    nxt.add(min(tuple(sorted(p[j] for j in v)) for p in perms))
  S=nxt
 return sorted(S)
def signature(t):return tuple(len(a&b) for a,b in combinations(t,2))
def covers(r,q):
 n=len(q); allrows=(1<<n)-1
 s=masks(q)
 r=r+(31,)
 @lru_cache(None)
 def picks(g):
  if not g:return [0]
  return [1<<i|p for i,u in enumerate(s) if u&-g&g and u&g==u for p in picks(g^u)]
 if any(not picks(allrows^x) for x in r):return False
 def rec(p,m=0):
  if not p:return True
  return any(rec(p[1:],m|v) for v in p[0] if not m&v)
 return all(rec(sorted([picks(allrows^x) for x in r if x>>i&1],key=len)) for i in range(n))
def start():
 d=defaultdict(list)
 for z in combinations_with_replacement(parts(5),3):
  q=[set(x+16*j for j,x in enumerate(w)) for w in zip(*z)]
  if len(set(map(tuple,map(sorted,q))))==5:d[signature(q)].append(q)
 for r in core():
  for q in d[signature(rows(r,5))]:
   if covers(r,q):yield r,q
if __name__=='__main__':
 a=list(start())
 print(len(a),Counter(len(r) for r,q in a))
def children(r,q):
 n=len(q);s=masks(q)
 bound=min((17 if j<5 else 16)-sum(u.bit_count() for u in s if u>>j&1) for j in range(n))
 if bound<=n:return
 d=defaultdict(list)
 for w in product(*(range(16*j,max(v for v in set().union(*q) if v//16==j)+2) for j in range(3))):
  z=set(w)
  if z in q or z<=set().union(*q[:5]):continue
  if sum(len(a&z) for a in q)+3+n+1>16:continue
  d[tuple(1+len(a&z) for a in q)].append(z)
 if not d:return
 for a in ext(r,n,4):
  short=sum(max(0,3-u.bit_count()) for u in a)
  if short>4*(bound-n-1):continue
  if any(u.bit_count()+bound-n-1<3 for u in a):continue
  R=rows(a,n+1)
  k=tuple(len(t&R[-1]) for t in R[:-1])
  for z in d.get(k,()):
   w=q+[z]
   if covers(a,w):yield a,w
def search():
 import json
 out=open('profiles','w')
 nodes=Counter();found=Counter()
 def go(r,q):
  n=len(q);nodes[n]+=1
  if n>5 and all(u.bit_count()>=3 for u in r):
   found[n]+=1
   print(json.dumps((r,[sorted(x) for x in q])),file=out,flush=True)
  for a,w in children(r,q):go(a,w)
 for j,(r,q) in enumerate(start()):
  if not j%10:print(j,nodes,found,flush=True)
  go(r,q)
 print(nodes,found)
if __name__=='__main__':search()
