import wings
from test67 import *
from model import check
from functools import reduce
def checked(m):
 G=graph(m,3)
 rows,ct=census(G)
 n=len(G);r=2*m+1
 # All survivors are represented by Q under a cycle rotation.
 Q=(0,1,2)
 assert {t for t in rows if rows[t]}=={(0,1,j+2) for j in range(r)}
 # The original deletion colouring proves the empty-subset test.
 _,cases=check(m,3)
 out,hist=priced(G,Q,rows[Q])
 assert not hist and len(out)==3884
 for j in range(r):
  p=[0,1]+[2+(i+j)%r for i in range(r)]
  for _ in range(3):p += [i+len(p) for i in p]+[2*len(p)]
  p+=list(range(len(p),n))
  assert all({p[x] for x in G[i]}==G[p[i]] for i in range(n))
  assert {tuple(sorted(p[x] for x in b)) for b in out}==set(rows[0,1,j+2])
 assert all(tuple(c['F']) in rows[tuple(c['T'])] for c in cases)
 ct.update({'n':n,'priced':r*len(out),'selected':len(cases)})
 return dict(ct)
def odd():
 # A small comparison of two necessary tests, without rank assumptions.
 G=[set() for i in range(13)]
 T=(0,1,2);B=tuple(range(3,8));A=B[:3]
 edges=list(combinations(T,2))+[(t,b) for b in B for t in T]+[(i,b) for b in A for i in range(8,13)]+[(8+i,8+(i+1)%5) for i in range(5)]
 for i,j in edges:G[i].add(j);G[j].add(i)
 assert set.intersection(*(G[b] for b in B))==set(T)
 assert all(len(set(R)-set(T))<=len(set(B)-D) for R,D in family(G).items())
 assert not priced(G,T,[B])[0]
 assert set.intersection(*(G[b] for b in A))-set(T)==set(range(8,13))
 return dict(n=len(G),Q=T,B=B,A=A,rank=4,passed_distance=True,cost=6)
if __name__=='__main__':
 results=[checked(m) for m in [4,8,12,44]]
 wings.run()
 obj=dict(models=results,anchored=json.load(open('wing.json')),oddcycle=odd())
 Path('results.json').write_text(json.dumps(obj,indent=2,sort_keys=True))
 print('ok')
