from itertools import combinations,product
import json
E=[(0,3),(1,3),(2,3),(1,4),(2,4),(0,5)]
pal=[sorted(set(range(7))-set(e)) for e in E] # 6 stands for h
def norm(x,i,j):
 for a,b in zip(E[i],E[j]):
  if x==b:return a
 return x
pairs=list(combinations(range(6),2))
dd=[(i,j) for i,j in pairs if not set(E[i])&set(E[j])]
def covers(x,pp):
 return all(norm(x[i],i,j)!=x[j] for i,j in pp)
def report(pp):
 vs=[x for x in product(*pal) if covers(x,pp)]
 y=next(([u,v] for u,v in combinations(vs,2) if all(a!=b for a,b in zip(u,v))),None)
 return dict(vertices=len(vs),edge=y)
R={'all':report(pairs),'disjoint':report(dd)}
print(R)
json.dump(R,open('vectors.json','w'),indent=2)
