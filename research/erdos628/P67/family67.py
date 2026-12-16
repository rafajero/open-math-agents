from model import *
from math import comb
def graph(m,a):
 G,l=build(m)
 for j in range(2*a):
  t={j%2}
  for d in l:t|={d+x for x in t}
  if j>=2:t.remove(sorted(t)[j//2])
  for v in t:G[v].add(len(G))
  G.append(t)
 return G
def family(G):
 return {(i,j,k):G[i]&G[j]&G[k] for i,r in enumerate(G) for j in r if j>i for k in r&G[j] if k>j}
if __name__=='__main__':
 for m in [4,8,12,44]:
  g=graph(m,3);L=family(g)
  print(m,len(L),Counter(map(len,L.values())),len(set(map(frozenset,L.values()))),sum(comb(len(a),5) for a in L.values()))
