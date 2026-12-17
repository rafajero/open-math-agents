from itertools import combinations,product,permutations
from collections import Counter
import json
exec(open('vectors.py').read().split('def covers')[0])
R={}
R['fixed']=min((sum(norm(x[i],i,j)!=x[j] for i,j in pairs),x) for x in product(*pal) if 6 not in x)
R['mixed']=min(sum((x[i]==6)!=(x[j]==6) for i,j in pairs) for x in product(*pal) if 0<x.count(6)<6)
# K4 minus a single cross edge. Check all possible binary types for the common part.
sg=[(0,None),(1,None),(None,0),(None,1)]+list(product(range(2),repeat=2))
col=[0,2,1,2,0,0,1,2]
for i,j in combinations(range(8),2):
 if (i,j)==(1,3):continue
 if all(x is None or y is None or x!=y for x,y in zip(sg[i],sg[j])):assert col[i]!=col[j]
# K4 itself has two bipartite remainders and needs four colours.
# Example: C7 joined to the Mycielskian of C7.
class Graph(dict):
 def __init__(self,edges=(),vs=()):
  super().__init__((v,set()) for v in vs)
  self.add_edges_from(edges)
 def add_edges_from(self,edges):
  for u,v in edges:self.setdefault(u,set()).add(v);self.setdefault(v,set()).add(u)
 def subgraph(self,S):return Graph(((v,w) for v in S for w in self[v]&S),S)
 def has_edge(self,u,v):return v in self[u]
 def number_of_edges(self):return sum(map(len,self.values()))//2
class nx:
 Graph=Graph
 cycle_graph=lambda n:Graph((v,(v+1)%n) for v in range(n))
 mycielskian=lambda A:Graph([(v,w) for v in A for w in A[v]]+[(v+7,w) for v in A for w in A[v]]+[(14,v+7) for v in A])
 disjoint_union=lambda A,B:Graph([(v,w) for v in A for w in A[v]]+[(v+7,w+7) for v in B for w in B[v]])
 is_bipartite=lambda G:good(G,2)

A=nx.cycle_graph(7);B=nx.mycielskian(A)
def good(G,k):
 nodes=set(G);p={}
 def solve():
  if not nodes:return True
  v=max(nodes,key=lambda i:(len({p[j] for j in G[i] if j in p}),len(G[i])))
  nodes.remove(v)
  for c in set(range(min(k,1+len(set(p.values())))))-{p[j] for j in G[v] if j in p}:
   p[v]=c
   if solve():return True
   del p[v]
  nodes.add(v)
  return False
 return solve()
for G,k in ((A,3),(B,4)):
 assert not good(G,k-1) and good(G,k)
 assert all(good(G.subgraph(set(G)-{v}),k-1) for v in G)
P=nx.disjoint_union(A,B)
P.add_edges_from(product(A,range(7,22)))
rows=[(a,14+b-3) for a,b in E]
assert any(good(P.subgraph(set(v)),3)==False for v in combinations(P,4)) and not any(all(P.has_edge(x,y) for x,y in combinations(v,2)) for v in combinations(P,5))
assert all(not P.has_edge(v,w) for L in [(0,2,4),(14,15,16)] for v,w in combinations(L,2))
rows=[(2*a,14+b-3) for a,b in E]
for e in rows:
 assert good(P.subgraph(set(P)-set(e)),5)
R['join']={'sizes':[len(A),len(B)],'edges':P.number_of_edges(),'rows':rows,'rank':7,'minimum':5}
# A 4-critical K where each single-tip odd cycle must touch d.
# search: K minus e bipartite, with the 4-cycle e,d and two free vertices.
V=set(range(8))
G=Graph([(0,1),(2,3),(0,3),(1,2),(4,5),(4,0),(4,3),(5,1),(5,2),(6,0),(6,1),(6,2),(7,0),(7,1),(7,3)])
assert not good(G,3)
for v in sorted(V):
 if not good(G.subgraph(V-{v}),3):V.remove(v)
assert all(good(G.subgraph(V-{v}),3) for v in V)
assert all(good(G.subgraph(V-{2,3,v}),2) for v in (0,1)) and good(G.subgraph(V-{0,1}),2)
R['evasion']=[(i,j) for i,j in combinations(sorted(V),2) if j in G[i]]
print(R)
json.dump(R,open('trials.json','w'))
