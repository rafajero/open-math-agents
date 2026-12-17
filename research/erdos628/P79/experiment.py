"""P79. Test the projected equations, not realizability of a critical graph."""
from itertools import permutations, product,combinations
import json
from collections import Counter
exec(open('vectors.py').read().split('def covers')[0])
V=set(range(6)); A={0,1,2}; B=V-A
# h has label 6, central vertex numbered 6 in stress.py, h vertex 14.
def fault(L,i,j,F):
 a,b=L[i],L[j];both=F[i]&F[j]
 if a==6 or b==6:return (a==6)!=(b==6)
 return (a in both or b in both) and not (a==b and len(both)==1)
def full_trial():
 d={}
 exec(open('stress.py').read().split('single=[]')[0],d)
 N=d['N'];q=d['q'];core=d['A'];h=14;Z=set(range(7,14))
 for i in range(17,21):N.append(set(range(17,21))-{i})
 W=set(range(21));K=set(range(17,21))
 # The four dummy vertices are pairwise adjacent; all are isolated from the old part.
 def ok(f):
  return all(f[i]!=f[j] for i,j in combinations(f,2) if j in N[i])
 def costs(s):
  for k in (1,2,3,4,5):
   D={}
   def rec():
    if len(D)==len(s):return True
    u=max(s-set(D),key=lambda x:(len({D[v] for v in N[x]&set(D)}),len(N[x])))
    for i in set(range(k))-{D[v] for v in N[u]&set(D)}:
     D[u]=i
     if rec():return True
     del D[u]
    return False
   if rec():return k
 assert costs(W)==4
 opts=[list(permutations(sorted(V-set(e)))) for e in E]
 def number(i,j,x,y):return sum(norm(a,i,j)!=b for a,b in zip(x,y))
 def find(M):
  j=len(M)
  if j==6:return M
  for v in opts[j]:
   if all(number(i,j,x,v)>=3 for i,x in enumerate(M)):
    r=find(M+[v])
    if r:return r
 M=find([]);assert M
 phi=[4,2,1,3,0,5,5]
 f=[];F=[];flips=0
 for i,e in enumerate(E):
  p={j:j for j in V-set(e)}
  p.update({14:6,15:max(V-set(e)),16:min(V-set(e))})
  for z in Z:p[z]=phi[z-7] if z in core[i] else 6
  p.update(dict(zip(sorted(K),M[i])))
  assert set(p)==W-q[i] and ok(p) and {p[y] for y in core[i]}==set(pal[i])
  f.append(p);F.append({phi[t-7] for t in core[i]-{14}})
  # Test one genuine bicoloured component flip making a non-anchor label disappear.
  for z in sorted(core[i]-{14,12,13}):
   T={z}
   while True:
    U=T|{w for v in T for w in N[v]&set(p) if p[w] in {6,p[z]}}
    if U==T:break
    T=U
   m={v:(6 if p[v]!=6 else p[z]) if v in T else p[v] for v in p}
   assert ok(m)
   if len({m[y] for y in core[i]})<5:
    flips+=1;break
 assert flips==6
 D={str((i,j)):number(i,j,M[i],M[j]) for i,j in pairs}
 scores=Counter(sum(fault(a,i,j,F) for i,j in pairs) for a in product(*[sorted(y) for y in F]))
 assert min(scores)==9
 ans={}
 for X in (A,B):
  hst=Counter()
  for v in product(*[sorted(X-set(e)) for e in E]):
   if set(v)!=X:continue
   C={z for i,k in enumerate(v) for z in f[i] if f[i][z]==k}
   assert C&V==X and 14 not in C
   hst[costs(C)]+=1
  ans[str(min(X))]=hst
 return dict(exampleRank=4,K4=M,distinct=D,kempeFails=flips,coverCosts=ans,scores=scores)
R=full_trial();print(R)
json.dump(R,open('experiment.json','w'),indent=2)
