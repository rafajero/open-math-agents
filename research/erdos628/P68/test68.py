"""P68. A finite test of the projected inequalities. Not a counterexample to Tihany."""
from itertools import combinations,permutations
from pathlib import Path
from collections import Counter
import json,subprocess

def build(m=22,more=32,third=False):
 G=[];f={};L=[];other=[];records=[];promised=set()
 def add(c,*neighbors):
  i=len(G);G.append(set());f[i]=c
  for v in neighbors: G[i].add(v);G[v].add(i)
  return i
 h=add(-1);b=add(-1,h);u=add(-1,h,b)
 for r in range(m):
  i=r%3;j=(r+1)%3;k=(r+2)%3;s=3+(r//3)%2;t=7-s
  y=add(i,h,b);w=add(j,h,b,y);q=add(k,h,y,w)
  Q=(y,w,q);L.append(Q)
  X=[add(s,b,*Q) for _ in range(3)]
  d=add(t,*Q)
  for l,v in enumerate((y,w)):
   Z=[add(t,b,v,*X) for _ in range(2+int(2*r+l<more))]
   for z in Z:
    T=(b,v,z);promised.add(T)
    for _ in range(2):add(k,*T)
   for x in X:
    T=(b,v,x);promised.add(T)
    for _ in range(4-len(Z)):add(k,*T)
  if third:
   e=add(k,b,*X);z=add(t,b,e,*X);T=(b,e,z);promised.add(T)
   for _ in range(3):add(i,*T)
   add(s,*Q)
  records.append([Q,X,d])
 for r in range(m):
  y=add(0,b);w=add(1,b,y);q=add(2,b,y,w)
  Q=(y,w,q);other.append(Q)
  for _ in range(4):add(3,*Q)
 return G,f,L,other,records,promised

def solve(G,Q,B=(),colors=5):
 Q=set(Q);V=set(range(len(G)))-Q
 def ix(v,c):return 1+v*colors+c
 clauses=[[ix(v,c) for c in range(colors)] for v in V]
 clauses.extend([-ix(v,c),-ix(w,c)] for v in V for w in G[v]&V if v<w for c in range(colors))
 clauses.extend([ix(v,c)] for c,v in enumerate(B))
 raw='p cnf %d %d\n'%(len(G)*colors,len(clauses))+''.join(' '.join(map(str,l))+' 0\n' for l in clauses)
 z=subprocess.run(['cadical','-q'],input=raw,text=True,capture_output=True,timeout=45)
 assert z.returncode in (10,20),z.stderr[:200]
 if z.returncode==20:return None
 pos={int(x) for l in z.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
 f=[next(c for c in range(colors) if ix(v,c) in pos) if v in V else -1 for v in range(len(G))]
 for c,v in enumerate(B):f[v]=c
 assert all(f[v]!=f[w] for v in V for w in G[v]&V)
 assert all(f[v]==c and Q<=G[v] for c,v in enumerate(B))
 return f

def run(name,m,more,third=False):
 G,f,L,O,records,promised=build(m,more,third)
 W=set(range(len(G)));K={0,1};u=2;h=0;b=1;S={0,1,2}
 C=lambda T:set.intersection(*(G[x] for x in T))
 D=W-K-{u}
 assert all(f[x] in range(5) and all(f[x]!=f[y] for y in G[x]&D) for x in D)
 assert u in C(K)
 assert all({f[x] for x in Q}==S and C(Q)&K=={a} for a,qs in [(h,L),(b,O)] for Q in qs)
 tri={(x,y,z):C((x,y,z)) for x in W for y in G[x] if x<y for z in G[x]&G[y] if y<z}
 assert max(len(G[x]&A) for A in tri.values() for x in A)==0
 assert any(tri.values())
 # A verified colouring and a K4 establish the ambient rank in the 4-colourable case.
 full=solve(G,(),(),4);upper=4
 if full is None:full=solve(G,(),(),5);upper=5
 assert full is not None
 rows=Counter();slots=Counter();ts={};witnesses=[];seen=set()
 for T,pool in tri.items():
  if len(pool)<5:continue
  relevant=T in L or T in O
  pairs=[]
  for i,j in permutations(range(5),2):
   Z={u}|{x for x in D if f[x] not in (i,j)}
   if Z.isdisjoint(T) and pool<=Z:pairs.append((i,j))
  if not relevant and not pairs:continue
  feasible=[]
  for B in combinations(sorted(pool),5):
   if C(B)!=set(T):continue
   g=solve(G,T,B)
   if g:
    feasible.append(B)
    witnesses.append(dict(T=T,B=B,g=g))
  if relevant:assert feasible,(T,pool)
  if T in L:
   ts[T]={a for B in feasible if h in B for a in combinations([x for x in B if x!=h],3)}
   slots.update(ts[T])
  if feasible and pairs:
   seen.add(T);rows.update(pairs)
 assert seen==promised,(promised-seen,seen-promised)
 def touch(A):
  return {(f[y],f[z]) for T in seen if set(A)<=tri[T] for y in T if f[y] in S for z in T if f[z] in {3,4}}
 hist=Counter(len(touch(a)) for a in slots)
 U=set.union(*(C(Q)-{h} for Q in L))
 for Q,A,r in records:
  assert len(touch(A))==2+int(third)
  assert (tuple(A) in ts[Q])== (not third)
  if not third:
   assert all(any(b not in G[v] for v in a) for a in ts[Q] if tuple(A)!=a)
   for y in Q:
    if b in G[y]:
     for x in A:
      R=(b,y,x)
      assert R in seen and C(R).isdisjoint(C(Q))
 if not third:
  assert sum(slots.values())==4*m and hist=={0:3*m,2:m} and max(slots.values())==1
  assert sum(rows.values())==2*(10*m+more)
  assert len(rows)==12 if m>=6 else True
 out=dict(name=name,n=len(W),edges=sum(map(len,G))//2,chi_at_most=upper,omega=4,triangles=len(tri),empty_small=sum(len(pool)<5 for pool in tri.values()),chosen=len(L),other=len(O),U=len(U),tested=sum(1 for _ in combinations(U,3)),contact_histogram=dict(hist),exact_total=sum(slots.values()),subtotal=sum(rows.values()),rows={str(x):n for x,n in sorted(rows.items())},charged_triangles=len(seen),rotated_checked=6*m if not third else 0,verified_colourings=len(witnesses))
 print(out,flush=True)
 Path(name+'.json').write_text(json.dumps(dict(summary=out,full=full,base=f,witnesses=witnesses,slots=[(x,n) for x,n in slots.items()]),sort_keys=True,separators=(',',':')))
 return out
if __name__=='__main__':
 out=[run('single',1,0),run('blocked',1,0,True),run('tight',22,32),run('larger',23,36)]
 Path('results.json').write_text(json.dumps(out,indent=2))
