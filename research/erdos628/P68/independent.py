"""Independent, solver-free checks of witnesses, projections, and the aggregate bounds."""
import json,itertools,math
from collections import Counter
from pathlib import Path
import test68,double,faces
C=itertools.combinations
cases=[('single',test68.build,(1,0)),('blocked',test68.build,(1,0,True)),('tight',test68.build,(22,32)),('larger',test68.build,(23,36)),('pivot',double.twin,(1,2)),('both',double.twin,(22,32)),('faces1',faces.twin,(1,1)),('faces22',faces.twin,(22,8))]
def check(case):
 n,build,args=case
 d=json.loads(Path(n+'.json').read_text());s=d['summary']
 G,f,L,O,R,pr=build(*args)
 W=set(range(len(G)));S={0,1,2};E={(a,b) for a in W for b in G[a] if a<b}
 assert all(a not in G[a] and all(a in G[b] for b in G[a]) for a in W)
 assert all(f[a]!=f[b] for a,b in E if a>2)
 assert all(d['full'][a]!=d['full'][b] for a,b in E) and max(d['full'])==3 and min(d['full'])==0
 assert {int(i):j for i,j in d['base'].items()}==f
 def com(T):return set.intersection(*(G[v] for v in T))
 tri={tuple(sorted((a,b,c))) for a,b in E for c in G[a]&G[b]}
 assert len(tri)==s['triangles']
 N={T:com(T) for T in tri}
 assert any(N.values()) and not any(G[x]&v for v in N.values() for x in v)
 assert sum(len(v)<5 for v in N.values())==s['empty_small']
 seen=set();slots=Counter()
 for row in d['witnesses']:
  T=tuple(row['T']);B=set(row['B']);g=row['g']
  assert len(g)==len(G) and all((g[x]==-1 if x in T else 0<=g[x]<5) for x in W)
  assert len(B)==5 and B<=N[T] and com(B)==set(T)
  assert {g[x] for x in B}==set(range(5))
  assert all(g[x]!=g[y] or g[x]==-1 for x,y in E)
  seen.add(T)
 assert all(T in seen for T in L+O)
 both=build!=test68.build
 sides=(1,2) if both else (1,)
 sums=[];paid={};stats=[]
 for b in sides:
  charges=Counter();paid[b]=set()
  for T,B in N.items():
   if len(B)<5:continue
   if 3-b in T or B&{0,b}:continue
   if T not in seen:
    assert all(com(A)!=set(T) for A in C(B,5)),(T,B)
    continue
   for i,j in C(range(5),2):
    if set(T)&{3-b} or B&{0,b}:continue
    if not {f[x] for x in T if x>=3}<={i,j}:continue
    if any(f[x] in (i,j) for x in B):continue
    charges[i,j]+=1;charges[j,i]+=1
    if (i in S)!=(j in S):paid[b].add(T)
  sums.append(sum(charges.values()))
  assert {str(k):v for k,v in charges.items()}==(s['rows'][b-1] if both else s['rows'])
 assert (sums if both else sums[0])==s['subtotal']
 U=set.union(*(N[T]-{0} for T in L))
 supports={Q:set() for Q in L}
 for row in d['witnesses']:
  T=tuple(row['T']);B=set(row['B'])
  if T in supports and 0 in B:supports[T].update(C(sorted(B-{0}),3))
 for Q,A in supports.items():slots.update(A)
 assert slots==Counter({tuple(a):z for a,z in d['slots']})
 assert len(U)==s['U'] and math.comb(len(U),3)==s['tested']
 hist=Counter();res=[0]*len(sides);free=0;upper=0;eligible=0;faces4=set()
 for Q in L:
  for A in C(sorted(N[Q]-{0}),3):
   eligible+=1
   contacts=[{T for T in paid[b] if set(A)<=N[T]} for b in sides]
   rows=[{frozenset(f[v] for v in T if v>2) for T in charge} for charge in contacts]
   p=not any(not set(A).isdisjoint(G[v]) for v in A)
   p=p and sum(map(len,rows))<=2 and not (set(A)<=G[1]&G[2])
   p=p and all(not set(A)<=G[b] or com([0,b,*A])==set(Q)&G[b] for b in [1,2])
   p=p and all(not set(A)<=B or not set(T).isdisjoint(Q) for T,B in N.items())
   upper+=int(p)
   if A not in supports[Q]:
    assert not p,(n,A)
    continue
   assert p
   for j,mix in enumerate(contacts):
    if not mix:res[j]+=1
    for T in mix:
     assert len(set(Q)&set(T))==1
     if n.startswith('faces'):
      for x in A:
       block={tuple(sorted(t)) for t in C([x,*T],3)}
       assert block<=seen
       faces4.add(tuple(sorted((x,*T))))
   free+=int(not any(contacts))
   hist[tuple(map(len,rows))]+=1
 assert upper==s['exact_total']==sum(slots.values())
 if n in ('both','faces22'):assert (upper,res,free)==(88,[66,66],44)
 if n.startswith('faces'):assert len(faces4)==s['opposite_faces']
 return dict(name=n,n=len(G),rank=4,omega=4,all_5colourings=len(d['witnesses']),charged_totals=sums,eligible=eligible,upper=upper,capacity=sum(slots.values()),reserve=res,refuge=free if both else None,checked_4cliques=len(faces4),missed_triangles=len(tri)-len(seen),small=s['empty_small'])
if __name__=='__main__':
 rows=[]
 for case in cases:
  a=check(case);print(a,flush=True);rows.append(a)
 Path('validation.json').write_text(json.dumps(rows,indent=2))
