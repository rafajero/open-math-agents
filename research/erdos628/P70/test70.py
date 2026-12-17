"""Finite tests of P70 against the previous low-rank models. No solver."""
from pathlib import Path
import json,sys
from collections import Counter
from itertools import product
root=Path(sys.argv[1] if len(sys.argv)>1 else '../P68')
sys.path.insert(0,str(root.absolute()))
from independent import cases
def audit(name,build,args):
 G,f,L,*_=build(*args)
 W=set(range(len(G)));H={0,1,2};S={0,1,2};F=W-H
 edges=[(x,y) for x in W for y in G[x] if x<y]
 assert all(f[x]!=f[y] for x,y in edges if x in F)
 result=Counter()
 z=json.loads((root/(name+'.json')).read_text());logs=[]
 assert all(z['full'][x]!=z['full'][y] for x,y in edges)
 for v in z['witnesses']:
  Q=tuple(v['T'])
  if Q not in L:continue
  g=v['g'];P=set.intersection(*(G[x] for x in Q));B=set(v['B'])
  assert B<=P and 0 in B and {g[x] for x in B}==set(range(5)) and all(g[x]!=g[y] or min(g[x],g[y])<0 for x,y in edges)
  result['witnesses']+=1
  R=W-P-set(Q);Y={x for x in F if f[x] not in S}-P;I=R-H-Y
  assert not I & P and {f[x] for x in Q}==S
  miss={x:set(Q)-G[x] for x in R};m={x:min(l) for x,l in miss.items()}
  for x in I:m[x]=next(y for y in Q if f[y]==f[x])
  m[1],m[2]=next((x,y) for x in sorted(miss[1]) for y in sorted(miss[2]) if x!=y)
  assert all(m[x] in miss[x] for x in R)
  conf=[(x,y) for x,y in edges if x in R and y in R and m[x]==m[y]]
  arms={t:{x for x in G[t]&I if m[x]==m[t]} for t in (1,2)}
  small=0
  for A,D in product(({1},arms[1]),({2},arms[2])):
   C=Y|A|D
   assert C<=R and all(x in C or y in C for x,y in conf)
   assert not any(G[x]&A for x in A) and not any(G[x]&D for x in D)
   result['covers']+=1
   result['three_via_merge']+=int(not any(G[x]&D for x in A))
   small+=int(not any(G[x]&D for x in A))
  E={x for x in P if g[x]==g[0]};X={x for x in R if g[x]==g[0]}
  T=set().union(*(G[x] for x in E)) & R
  hard=set();a=m.copy()
  for y in T:
   choices=miss[y]-{m[x] for x in G[y]&X}
   if choices:a[y]=min(choices)
   else:hard.add(y)
  got={y for y in T if any(a[y]==a[x] for x in G[y]&X)}
  assert got==hard and all(a[x]==m[x] for x in X)
  result['failed_spectrum']+=int(len({g[x] for x in got})<4)
  result['few_endpoints']+=int(len(got)<4)
  logs.append([Q,sorted(hard),len(arms[1]),len(arms[2]),small])
 assert set(L)=={v[0] for v in logs}
 result['distinct']=len(L)
 result["some_merge"]=len({v[0] for v in logs if v[-1]})
 return dict(name=name,order=len(G),**result,rows=logs)
if __name__=='__main__':
 z=[audit(*v) for v in cases]
 Path('tests.json').write_text(json.dumps(z,indent=2))
 print(sum((Counter({k:v for k,v in d.items() if isinstance(v,int)}) for d in z),Counter()))
