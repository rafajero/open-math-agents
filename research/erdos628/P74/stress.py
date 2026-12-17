from itertools import combinations, product
from collections import Counter
import json
def graph7():
 V=range(7)
 ed=list(combinations(V,2))
 dist=Counter()
 def visit(k,nb,count):
  if k<21:
   i,j=ed[k]
   visit(k+1,nb,count)
   if not nb[i]&nb[j]:
    nb[i]|=1<<j
    nb[j]|=1<<i
    visit(k+1,nb,count+1)
    nb[i]^=1<<j
    nb[j]^=1<<i
   return
  if 0 in nb:return
  deg=[x.bit_count() for x in nb]
  if any(deg[i]+deg[j]<4 for i,j in ed if nb[i]>>j&1):return
  s=1
  for _ in range(6):
   for i in V:
    if s>>i&1:s|=nb[i]
  assert s==127 and count>=6
  dist[count]+=1
 visit(0,[0]*7,0)
 return dict(universe=2**21,accepted=sum(dist.values()),edges=dist)
def masks():
 tot=Counter()
 for word in product([0,1],repeat=3):
  if sum(word) in (0,3):continue
  origins=[i for i in range(3) if word[i-1]!=word[i-2]]
  assert len(origins)==2
  for mask in product([0,1],repeat=3):
   num=sum(mask[i] for i in origins)
   assert num==sum(mask)-mask[word.index(2-sum(word))]
   tot[num]+=1
 for p,q in product(range(1,5),range(4)):
  g=lambda x:x*(4-x)
  assert g(p-1)+g(q+1)-g(p)-g(q)==2*(p-q-1)
 return dict(patterns=48,selected=tot,swaps=16)
def torsion():
 # K_{6,6,6,6}. No claim of colour feasibility.
 h=Counter()
 for D in product(range(6),repeat=4):
  h[sum(1 for i in range(4) if D[i]!=(-sum(D[:i]+D[i+1:]))%6)]+=1
 assert h=={0:216,4:1080}
 assert sum(t*n for t,n in h.items())==5*4*6**3
 assert sum((4-t)*n for t,n in h.items())==4*6**3
 # one exchanged representative. Each other part contains five outside twins
 # which see exactly the other two vertices of the projected triangle.
 def singles(D,H):
  return sum(1 for a in range(4) for b in range(4) if a!=b for j in range(6) if j!=D[b]
    if sum(i in H for i in range(4) if i!=a and i!=b)==1)
 s=singles((0,0,0,0),{0})+singles((1,0,0,0),{1,2,3})
 assert s==60<12*6
 return dict(order=24,chi=4,degree_common=6,marks=h,initial_S=0,after_switch_S=s,outside=0)
if __name__=='__main__':
 tests=[graph7(),masks(),torsion()]
 print(tests)
 open('stress.json','w').write(json.dumps(tests,indent=2))
