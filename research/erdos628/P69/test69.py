"""Run against the unmodified P68 data in ../P68 or in the folder named on the command line."""
from pathlib import Path
from collections import Counter
from itertools import combinations, permutations
import json,sys
root=Path(sys.argv[1] if len(sys.argv)>1 else '../P68')
sys.path.insert(0,str(root.absolute()))
from independent import cases
def audit(name,build,args):
 G,f,L,O,R,domains=build(*args)
 W=set(range(len(G)));E=[(a,b) for a in W for b in G[a] if a<b]
 z=json.loads((root/(name+'.json')).read_text())
 result=Counter();cases=[]
 for v in z['witnesses']:
  Q=tuple(v['T'])
  if Q not in L:continue
  g=v['g'];D=W-set(Q);H=set.intersection(*(G[x] for x in Q));B=set(v['B'])
  assert B<=H and 0 in B and {g[x] for x in B}==set(range(5)) and all(g[x]!=g[y] or min(g[x],g[y])<0 for x,y in E)
  result['witnesses']+=1
  # Tokens outside Gamma, use distinct misses on b=1,u=2 whenever possible.
  M={x:sorted(set(Q)-G[x]) for x in D-H};a={x:p[0] for x,p in M.items()}
  a[1],a[2]=next((x,y) for x in M[1] for y in M[2] if x!=y)
  def reach(S,r,s,mode):
   Z=set(S);w=list(Z)
   while w:
    x=w.pop()
    for y in G[x]-Z:
     if g[y] not in (r,s):continue
     if mode==1 and {x,y}=={1,2}:continue
     if mode==2 and g[x]==s and a.get(x)!=a.get(y):continue
     Z.add(y);w.append(y)
   return Z
  for r,s in combinations(range(5),2):
   A={x for x in H if g[x]==r};C={x for x in H if g[x]==s};J=reach(A,r,s,0)
   result['pairs']+=1
   if not J&C:
    result['disconnected']+=1
    v2=[r+s-g[x] if x in J else g[x] for x in W]
    assert all(v2[x]!=v2[y] or min(v2[x],v2[y])<0 for x,y in E)
    assert all(v2[x]!=r for x in H)
   for r0,s0,S,T in [(r,s,A,C),(s,r,C,A)]:
    R0=reach(S,r0,s0,2);result['ordered']+=1
    if R0&T:continue
    result['no_route']+=1
    if J&C:result['ordinary_but_not_directed']+=1
    # Certify the cut by an actual recolouring on W, not just the search.
    c={x:Q.index(x) for x in Q}
    other=sorted(set(range(5))-{r0,s0})
    for x in D:
     if g[x] in other:c[x]=4+other.index(g[x])
     elif (x in R0)==(g[x]==r0):c[x]=3
     else:c[x]=Q.index(a[x])
    assert set(c.values())<=set(range(7)) and all(c[x]!=c[y] for x,y in E)
  r,s=g[1],g[2];A={x for x in H if g[x]==r};C={x for x in H if g[x]==s}
  if A&G[2] and C&G[1]:
   result['bridge_test']+=1
   assert reach(A,r,s,0)&C
   if not reach(A,r,s,1)&C:
    cases.append(list(Q));result['fails_bypass']+=1
 assert set(L)<={tuple(w['T']) for w in z['witnesses']},(name,result,len(L))
 return dict(name=name,**result,triangles_without_bypass=cases)
if __name__=='__main__':
 vals=[audit(*p) for p in cases]
 for r in vals:print({k:v for k,v in r.items() if not isinstance(v,list)})
 Path('tests.json').write_text(json.dumps(vals,indent=2))
