"""The projection alone can cut the P68 possible set strictly. Low rank only."""
from itertools import combinations
from pathlib import Path
import json
def build(n):
 G=[];f=[];L=[]
 def add(c,neighbours):
  v=len(G);G.append(set(neighbours));f.append(c)
  for t in neighbours:G[t].add(v)
  return v
 h=add(-1,[]);b=add(-1,[h]);u=add(-1,[h,b])
 for i in range(n):
  x=add(3,[]);y=add(4,[])
  for r in range(2):
   p=add(3,[]);q=add(4,[]);Q=[]
   for c in range(3):Q.append(add(c,[h,x,y,p,q]+Q))
   L.append(frozenset(Q))
 W=set(range(len(G)));H={h,b,u}
 e=[(a,d) for a in W for d in G[a] if a<d]
 assert all(f[a]!=f[d] for a,d in e if a not in H)
 col=[3,0,1]+[min(i,3) for i in f[3:]]
 assert all(col[a]!=col[d] for a,d in e)
 tri={frozenset([a,d,t]) for a,d in e for t in G[a]&G[d]}
 P={T:set.intersection(*(G[t] for t in T)) for T in tri}
 rows=[]
 for Q in L:
  assert Q in tri and P[Q]&H=={h} and len(P[Q])==5
  old=new=0
  for A in map(set,combinations(sorted(P[Q]-{h}),3)):
   assert all(not (G[x]&A) for x in A)
   assert not (A&G[b]) and not (A&G[u])
   # Only Q has A as common neighbours. It avoids both base edges,
   # so by the charged-triangle lemma there is no mixed contact.
   assert [T for T in tri if A<=P[T]]==[Q]
   old+=1
   new+=int(all(len((A|{h})&P[T])<=2+len(T&Q) for T in tri))
  assert (old,new)==(4,2)
  rows.append([sorted(Q),old,new])
 return dict(name='trace-'+str(n),order=len(G),rank=4,selected=len(L),p68=4*len(L),p70=2*len(L),rows=rows)
if __name__=='__main__':
 v=build(11);print({k:e for k,e in v.items() if k!='rows'})
 Path('prune70.json').write_text(json.dumps(v,indent=2))
