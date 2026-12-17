"""Rank 8 without a join. See README for lower bounds."""
from collections import deque
from itertools import combinations,permutations
from pathlib import Path
import json
def build(n):
 assert n>=5 and n%2
 G=[{(x+1)%n,(x-1)%n} for x in range(n)];steps=[n]
 def reduced(x):
  return [-1 if i==x else ((i-x-1)%n)%2 for i in range(n)]
 def regular():return [i%2 if i!=n-1 else 2 for i in range(n)]
 full=regular();delcol=[reduced(x) for x in range(n)]
 for k in range(3,5):
  N=len(G);steps.append(2*N+1)
  # If vertex x is deleted, colour the shadows by a new label and the root by an old one.
  # If shadow x' is deleted, lift the colouring of D-x to original and shadow vertices,
  # colour x and the root with the extra label.
  # If the root is deleted, use the lifted full colouring.
  oldpart=[c+[k-1]*N+[0] for c in delcol]
  clones=[[j if j>=0 else k-1 for j in c]+c+[k-1] for c in delcol]
  delcol=oldpart+clones+[full+full+[-1]]
  full=full+full+[k]
  G=[A|{N+y for y in A} for A in G]+[A|{2*N} for A in G]+[set(range(N,2*N))]
 N=len(G);h=N-1;F=G;V=set(range(N))
 assert all(not F[x]&F[y] for x in V for y in F[x])
 L=sorted(x for x in F[h] if len(F[x])==4)[:22]
 assert len(L)==22
 # Join F and an edge, then take one more Mycielskian.
 a,b=N,N+1;J=[t|{a,b} for t in F]+[V|{b},V|{a}];M=N+2
 D=[c+[4,5] for c in delcol]+[full+[-1,5],full+[5,-1]]
 k=7;orig=full+[5,6]
 d=[c+[k-1]*M+[0] for c in D]+[[j if j>=0 else k-1 for j in c]+c+[k-1] for c in D]+[orig+orig+[-1]]
 W=[t|{M+y for y in t} for t in J]+[t|{2*M} for t in J]+[set(range(M,2*M))]
 E=[(i,j) for i in range(len(W)) for j in W[i] if i<j]
 for i,c in enumerate(d):
  assert c[i]==-1 and c.count(-1)==1 and set(c)==set(range(-1,7)) and all(c[x]!=c[y] for x,y in E)
 seen={0};pile=[0]
 while pile:
  t=set(range(len(W)))-W[pile.pop()]-seen
  seen.update(t);pile.extend(t)
 assert len(seen)==len(W)
 data=[];U=set()
 for x in L:
  Q={a,b,x};P=W[a]&W[b]&W[x];c=delcol[x]+[-1,-1]+[4]*M+[0]
  assert len(P)==8 and all(c[y]!=c[z] or y in Q or z in Q for y,z in E)
  assert {c[y] for y in P}==set(range(5)) and {z for z in P if c[z]==c[h]}=={h}
  old=P&V;sh=P-old
  assert len(old)==len(sh)==4
  Ts=set()
  for y in sh:
   B=old|{y}
   assert {c[z] for z in B}==set(range(5))
   Ts.update(combinations(sorted(B-{h}),3))
  assert len(Ts)==13
  U.update((x,T) for T in Ts)
  data.append([x,sorted(old),sorted(sh)])
 assert len(U)==286
 return dict(name='nojoin-'+str(n),order=len(W),vertex_deletions=len(d),chi=8,omega=4,join=False,anchor=h,triangles=22,M=22,credit=66,incidences_witnessed=len(U),rows=data)
if __name__=='__main__':
 z=[build(n) for n in [23,45,89]]
 Path('rank70.json').write_text(json.dumps(z,indent=2))
 for d in z:print({k:v for k,v in d.items() if k!='rows'})
