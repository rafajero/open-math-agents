"""A sharp family for the total, without the disjoint base triangle.
No SAT solver required.  The lower rank argument is given in README.md."""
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
 for k in range(3,6):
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
 W=set(range(len(G)));h=len(G)-1
 E=[(i,j) for i in W for j in G[i] if i<j]
 assert all(not G[i]&G[j] for i,j in E)
 assert set(full)==set(range(6)) and all(full[i]!=full[j] for i,j in E)
 for i,c in enumerate(delcol):
  assert c[i]==-1 and set(c)==set(range(-1,5)) and c.count(-1)==1 and all(c[a]!=c[b] for a,b in E)
 # Join with an edge outside G. Any clique contains at most two vertices of G.
 # Q is that edge with a vertex of degree 5 adjacent to h.
 L=sorted(x for x in G[h] if len(G[x])==5)[:22]
 assert len(L)==22
 taken=set();counts=[];paths=0
 for x in L:
  c=delcol[x];B=G[x];X=B-{h};assert len(X)==4 and {c[v] for v in B}==set(range(5))
  triples=list(combinations(sorted(X),3))
  for A in triples:taken.add((A,x))
  counts.append([x,sorted(B)])
  for i,j in combinations(B,2):
   seen={i};z=[i]
   while z:
    for y in G[z.pop()]-seen:
     if c[y] in (c[i],c[j]):seen.add(y);z.append(y)
   assert j in seen;paths+=1
 assert len(taken)==88
 # A triangle consisting of one universal vertex and an edge not meeting the two universal vertices
 # leaves the other universal vertex and a subgraph of rank >=5. A 4-colouring of G minus
 # the edge endpoints would force a common neighbour by the palette lemma, impossible.
 return dict(name='rank8-'+str(n),order=len(G)+2,sizes=steps,chi=8,omega=4,deleted_vertex_checks=len(delcol),anchor=h,side=len(L),total=len(taken),distinct_triples=len({i for i,j in taken}),ordinary_paths=paths,triangles_by_third_and_common_neighbours=counts)
if __name__=='__main__':
 z=[build(n) for n in [23,45,89]]
 Path('rank8.json').write_text(json.dumps(z,indent=2))
 for r in z:print({k:v for k,v in r.items() if not isinstance(v,list)})
