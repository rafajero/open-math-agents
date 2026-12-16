"""Exact local lists in a 22-triangle anchored test, outside Lean."""
from model import myc
from itertools import combinations
import subprocess,json,hashlib
from pathlib import Path
from collections import Counter
from test67 import priced, family
def winggraph(r=23):
 C=[{(i-1)%r,(i+1)%r} for i in range(r)]
 H=myc(C);h=2*r;k={h+1,h+2}
 G=[s|k for s in H]+[set(range(h+3))-{i} for i in sorted(k)]
 for _ in range(2):G=myc(G)
 return G,k,h
def rot(r,d):
 p=[(i+d)%r for i in range(r)]+[r+(i+d)%r for i in range(r)]+list(range(2*r,2*r+3))
 for _ in range(2):p+= [i+len(p) for i in p]+[2*len(p)]
 return p
def solve(G,Q,B):
 V=set(range(len(G)))-Q
 ix=lambda i,a:1+5*i+a
 cl=[[ix(i,c) for c in range(5)] for i in V]
 cl.extend([-ix(i,a),-ix(i,b)] for i in V for a,b in combinations(range(5),2))
 cl.extend([-ix(i,c),-ix(j,c)] for i in V for j in G[i]&V if i<j for c in range(5))
 cl.extend([ix(i,c)] for c,i in enumerate(B))
 raw='p cnf %d %d\n'%(len(G)*5,len(cl))+''.join(' '.join(map(str,l))+' 0\n' for l in cl)
 z=subprocess.run(['cadical','-q'],input=raw,text=True,capture_output=True,timeout=45)
 assert z.returncode in (10,20),z.stderr[:200]
 if z.returncode==20:return None
 pos={int(x) for l in z.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
 f=[next(c for c in range(5) if ix(v,c) in pos) if v in V else -1 for v in range(len(G))]
 verify(G,Q,B,f)
 return f
def verify(G,Q,B,f):
 assert all(0<=c<5 and all(f[j]!=c for j in G[i]-Q) for i,c in enumerate(f) if i not in Q)
 assert len({f[v] for v in B})==5 and all(Q<=G[v] for v in B)
def run(r=23):
 G,k,h=winggraph(r)
 common=lambda T:set.intersection(*(G[i] for i in T))
 Q=k|{r};W=common(Q)-{h}
 cand=[(h,)+t for t in combinations(sorted(W),4)]
 allrec=[B for B in cand if common(B)==Q]
 L=family(G)
 filtered=[B for B in allrec if all(len(set(R)-Q)<=len(set(B)-D) for R,D in L.items())]
 cheap,hist=priced(G,Q,allrec)
 assert set(cheap)==set(filtered)
 # Triangle on a potential base edge and a clone of a hub.
 base={h,r+22,2*r+3+min(k)}
 assert tuple(sorted(base)) in L and len(common(base))==2
 assert all(common(k|{r+j})&{h,r+22}=={h} and base.isdisjoint(k|{r+j}) for j in range(22))
 assert max(sum(v in G[w] for v in D) for D in L.values() for w in D)==0
 print(len(G),len(W),len(cand),len(allrec),len(cheap),hist,flush=True)
 sol={}
 for j,B in enumerate(cheap):
  f=solve(G,Q,B)
  if f:sol[B]=f
  if j%30==0:print(j,len(sol),flush=True)
 Path('witnesses.json').write_text(json.dumps([dict(B=B,f=f) for B,f in sol.items()],sort_keys=True))
 assert len(sol)==len(cheap)==242
 units={};U=set();ts=set()
 for j in range(22):
  p=rot(r,j)
  assert all(G[p[i]]=={p[v] for v in G[i]} for i in range(len(G)))
  R=k|{r+j};U.update(common(R)-{h})
  seen=set()
  for B,f in sol.items():
   C=tuple(p[v] for v in B)
   g=[-1]*len(G)
   for v,a in enumerate(f):g[p[v]]=a
   verify(G,R,C,g)
   for a in combinations(C[1:],3):
    seen.add(tuple(sorted(a)))
  for a in seen:units.setdefault(a,[]).append(r+j)
  ts.add(len(seen))
 assert len(ts)==1
 captable=[{'A':A,'tips':units.get(A,[]),'c':len(units.get(A,[]))} for A in combinations(sorted(U),3)]
 Path('capacities.json').write_text(json.dumps(captable,sort_keys=True,separators=(',',':')))
 out=dict(swapped_base=sorted(base),base_neighbours=sorted(common(base)),triangle_count=len(L),distance=len(filtered),vertices=len(G),Q=sorted(Q),h=h,triangles=22,U=len(U),available=len(captable),hist=dict(Counter(i['c'] for i in captable)),total=sum(i['c'] for i in captable),pinned=len(cand),recover=len(allrec),priced=len(cheap),realized=len(sol),per_triangle=ts.pop(),rejected_by_cost=dict(hist))
 Path('wing.json').write_text(json.dumps(out,indent=2))
 print(out)
if __name__=='__main__':run()
