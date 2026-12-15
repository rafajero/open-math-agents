"""LKS-06. Exhaustive structural checks. Run with Python 3, assertions enabled."""
from itertools import combinations, combinations_with_replacement
from collections import Counter
from verify5 import enc,edge,signature,host,spider,check,H,L

def enum():
 d={'()':[set()]}
 for n in range(1,13):
  e={}
  for t in d.values():
   for i in range(n):
    w=[a.copy() for a in t]+[set()];edge(w,i,n)
    e.setdefault(signature(w),w)
  d=e
  if n>=5: yield n+1,list(d.values())
def dist(t,r):
 ls=[r];q={r:0}
 for i in ls:
  for j in t[i]:
   if j not in q:q[j]=q[i]+1;ls.append(j)
 return q
def legs(a,b,c):
 t=[set() for _ in range(1+a+b+c)]
 n=0
 for l in [a,b,c]:
  v=0
  for i in range(l):
   n+=1;edge(t,v,n);v=n
 return t
def path(m):
 t=[set() for i in range(m+4)]
 for i in range(1,m):edge(t,i-1,i)
 for j,i in enumerate([1,4,5,m]):edge(t,i-1,m+j)
 return t
def tests():
 observed=set()
 for n,trees in enum():
  assert len(trees)=={6:6,7:11,8:23,9:47,10:106,11:235,12:551,13:1301}[n]
  if n<9:continue
  for idx,t in enumerate(trees):
   k=n-1
   D={i for i,q in enumerate(t) if len(q)>1}
   J={i for i in D if t[i]<=D}
   d=max(max(dist(t,i).values()) for i in range(n))
   state='other'
   info=dict(k=k,leaves=n-len(D),diameter=d)
   if n-len(D)==4 and 9<=k<=11 and not any(t[i]&t[j] for i,j in combinations(J,2)):
    if k==9:
     tips={i for i in D if len(t[i]&D)==1}
     assert len(J)>=2 and all(2<=len(t[i])<=4 and min(dist(t,i)[z] for z in tips)<=2 for i in J)
     state='near'
    else:
     assert signature(t)==signature(path(k-3))
     state='path'
   if n-len(D)==3 and 6<=d<=8 and d<=k-2:
    core,=[i for i in D if len(t[i])==3]
    a,b,c=sorted(dist(t,core)[i] for i in range(n) if i not in D)
    assert min(a,b,c)>=2 and signature(t)==signature(legs(a,b,c))
    observed.add((a,b,c))
    state='short';info['arms']=[a,b,c]
   yield '%02d-%04d'%(k,idx),enc(t),state,info
 assert observed=={(2,2,4),(2,3,3),(2,2,5),(2,3,4),(3,3,3),(2,2,6),(2,3,5),(2,4,4),(3,3,4),(3,3,5),(3,4,4),(4,4,4)}
def old():
 g=host(5,'p5');t=spider()
 f=[0,1,4,7,2,5,8,10,3,6,9,11]
 check(g,t,f)
 assert max(len(g[y]&H) for y in L)==3
 assert min(len(g[x]&H) for x in H)==5
 return enc(g),enc(t),f
if __name__=='__main__':
 assert __debug__
 rows=list(tests())
 print(len(rows),Counter(z[2] for z in rows),Counter((z[3]['k'],z[2]) for z in rows if z[2]!='other'));print(old()[2])
