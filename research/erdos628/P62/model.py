"""Erdos 628 P62. Stress test for the local information on ONE base K.
This graph has chromatic number FIVE. It is NOT a counterexample.
Python >=3.10, standard library only. P57 supplies R and its rainbow deletions."""
import json,collections,sys,hashlib
from pathlib import Path
from itertools import combinations, permutations
n=int(sys.argv[1]) if len(sys.argv)>1 else 19
assert n>=2
G=[]
def vertex():
 G.append(set());return len(G)-1
def edge(x,y):
 assert x!=y
 G[x].add(y);G[y].add(x)
def join(x,A):
 for y in A:edge(x,y)
R=set(vertex() for _ in range(14))
K=[vertex(),vertex()]
a,b=K
edge(a,b)
Rdata=json.loads(Path('local14.json').read_text())
for x in R:
 join(x,Rdata[x]['neighbors']);join(x,K)
u=0
labels=set(range(5))
root=Rdata[u]['colors']
xx=next(x for x in sorted(R) if root[x]==0)
assert xx!=u
# Join u to a Mycielski C5 with apex v. One gadget for each ordered i,j.
# In the f-colouring, use the three colours other than i,j on its ten other points.
gad=[]
cycle=[0,1,0,1,2]
for i,j in permutations(range(5),2):
 v=next(t for t in Rdata[u]['neighbors'] if root[t]==j)
 c=[vertex() for _ in range(5)]
 d=[vertex() for _ in range(5)]
 join(u,c+d);join(v,d)
 for k in range(5):
  edge(c[k-1],c[k]);join(d[k],[c[k-1],c[(k+1)%5]])
 gad.append((v,c,d,i,j))
# All L(x,h) vertices see exactly h in K and x in R.
# A 5-cube provides each vertex with five usable witnesses.
parts={};cubes=[];block={};side={};cubeAt={}
def make(x,h,par):
 y=vertex();edge(y,x);edge(y,h);side[y]=(x,h);block[y]=par;return y
def cube(x,h,p=None):
 base=block[p] if p is not None else 0
 q=[p if i==0 and p is not None else make(x,h,base^(i.bit_count()%2)) for i in range(32)]
 for i,w in enumerate(q):
  for j in range(5):edge(w,q[i^(1<<j)])
  cubeAt[w]=(q,i)
 cubes.append(q)
for x in sorted(R):
 for h in K:
  first=len(G)
  if (x,h)==(xx,a):
   A=[make(x,h,0) for _ in range(n)]
   B=[make(x,h,1) for _ in range(4)]
   C=[make(x,h,1) for _ in range(n)]
   for y,z in zip(A,C):join(y,B+[z])
   for p in B+C:cube(x,h,p)
  else:cube(x,h)
  parts[x,h]=list(range(first,len(G)))
W=set(range(len(G)));J=W-set(K);Y=J-R
def common(T):return set.intersection(*(G[x] for x in T))
def proper(F,S):
 assert all(0<=F[x]<5 for x in S)
 assert all(F[x]!=F[y] for x in S for y in G[x] if y in S and x<y)
def palette(F,S):return {F[x] for x in S}
def fill(F,special=False):
 for v,c,d,i,j in gad:
  pool=sorted(labels-({i,j} if special else {F[u],F[v]}))
  for t,r in enumerate(cycle):F[c[t]]=F[d[t]]=pool[r]
 for (x,h),pts in parts.items():
  pool=sorted(labels-{F[x],F[h]})
  if special and (x,h)==(xx,a):pool=[1,2]
  for p in pts:F[p]=pool[block[p]]
 if special:
  for p in B:F[p]=3
def canon(F,D):
 m={}
 return bytes(m.setdefault(F[x],len(m)) for x in sorted(D))
assert common(K)==R and all(set(Rdata[x]['neighbors'])==G[x]&R for x in R)
assert all(not (G[x]&G[y]&R) for x in R for y in G[x]&R)
assert all(not (G[x]&R)<=(G[y]&R) for x in R for y in R-{x})
assert all(len(G[x]&R)==5 for x in R)
assert all(G[y]&R=={x} and G[y]&set(K)=={h} for y,(x,h) in side.items())
assert all(len(G[x]&Y&G[h])>=7 for h in K for x in R)
assert all(G[y]&G[x]&Y&G[h] for y,(x,h) in side.items())
# Clique number exactly 4.
assert all(not (G[v]&G[w]&G[x]&G[y]) for v in W for w in G[v] if w>v
 for x in G[v]&G[w] if x>w for y in G[v]&G[w]&G[x] if y>x)
assert all(w in G[v] for v,w in combinations([a,b,u,9],2))
full=[-1]*len(W)
for x in R:full[x]=int(x>=7)
full[a]=2;full[b]=3
fill(full);proper(full,W)
def can(S,k):
 # Exhaustive DSATUR, with canonical introduction of new colours.
 colors={}
 def dfs(left,used):
  if not left:return True
  def taken(x):return {colors[y] for y in G[x] if y in colors}
  v=max(left,key=lambda x:(len(taken(x)),len(G[x]&S)))
  for i in set(range(min(k,used+1)))-taken(v):
   colors[v]=i
   if dfs(left-{v},max(used,i+1)):return True
   del colors[v]
  return False
 return dfs(S,0)
f=None
systems=[]
for x in sorted(R):
 F=[-1]*len(W)
 for i,j in enumerate(Rdata[x]['colors']):F[i]=j if j is not None else -1
 fill(F,x==u)
 T=set(K)|{x};H=common(T)
 proper(F,W-T);assert palette(F,H)==labels
 systems.append((T,H,F))
 if x==u:f=F
def zone(i,j):
 return {x for x in J if x==u or (f[x]!=i and (x in R or f[x]!=j))}
def D(S):return {x for x in J if x==u or f[x] not in S}
for v,c,d,i,j in gad:
 X=zone(i,j);Z=X&zone(j,i)
 assert Z==D({i,j}) and set(c+d+[u,v])<=X
 assert not can(set(c+d+[u,v]),4)
 assert set(c+d+[u])<=Z and not can(set(c+d+[u]),3)
 assert len(palette(f,Z-{u}))==3
for S in combinations(range(5),3):
 win=D(S)
 assert len(palette(f,win-{u}))==2
 assert any((G[x]&win&G[u]) for x in win&G[u])
# For every base contact, simultaneously store one fixed colouring and its witnesses.
E=[(p,x,h) for p,(x,h) in side.items()]
tests=[]
for p,x,h in E:
 F=full[:]
 T={h,x,p}
 if p in A:
  r=A.index(p)
  for y in A:F[y]=4
  for i,q in enumerate(B):F[q]=i
  for z in C:F[z]=0
  F[C[r]]=4
  for z in B+C:
   q,_=cubeAt[z]
   for l,t in enumerate(q):
    if l:F[t]=0 if l.bit_count()%2==0 else (2 if F[z]==1 else 1)
  cert=set(B+[C[r]])
 else:
  q,i=cubeAt[p];cert={q[i^(1<<j)] for j in range(5)}
  # Colour the opposite side first, then greedily fill the side of p.
  for t in q:
   if block[t]!=block[p]:F[t]=0
  for j,t in enumerate(sorted(cert)):F[t]=j
  for t in q:
   if block[t]==block[p] and t!=p:
    F[t]=min(labels-palette(F,(G[t]-T)&set(q)))
  # The cube root may be an anchor joined to the star leaves.
  if (x,h)==(xx,a):
   for y in A:F[y]=0
   for w in B+C:
    if w!=q[0]:
     for j,t in enumerate(cubeAt[w][0]):F[t]=1-j.bit_count()%2
   if q[0]!=p and F[q[0]]==0:
    F=[(v+1)%5 if t in q else v for t,v in enumerate(F)]
 proper(F,W-T)
 assert len(cert)==5 and cert<=common(T) and palette(F,cert)==labels
 assert common(cert)==T
 systems.append((T,cert,F))
 if x!=u:tests.append((T,cert,F,p,x,h))
# All directed distances, including contacts in different components.
for t,c,_ in systems:
 for v,d,_ in systems:
  assert len(v-t)<=len(c-d)
# Per-window records. Include all simultaneous good hits, not just one triple per hit.
out=[];counts=collections.Counter()
details=[]
for t,c,F in systems:
 assert common(c)==t
 details.append([sorted(t),sorted(c),hashlib.sha256(bytes(v+1 for v in F)).hexdigest()])
for S in combinations(range(5),3):
 win=D(S);fib=collections.defaultdict(list)
 for t,c,F,p,x,h in tests:
  if t&win or len(c-win)>1:continue
  fib[canon(F,win)].append((t,c,F,p))
  counts[p]+=1
 for tr,rows in fib.items():
  if len(rows)>1:
   assert len(set.intersection(*(r[0] for r in rows)))==2
   g=rows[0][2];groups=collections.defaultdict(list)
   for t,c,F,p in rows:
    assert len(c-win)==1
    groups[frozenset(palette(g,c&win))].append((t,c,F))
   assert len(groups)<=5
   for P,r in groups.items():
    assert len(P)==4
    for t,c,F in r:
     w,=c-win
     for v,d,_ in r:
      if t!=v:
       assert w not in d and not G[w]&(v-t)
       assert all(F[w]==F[j] for j in v-t)
 out.append([list(S),sum(map(len,fib.values())),len(fib),max(map(len,fib.values()),default=0)])
assert len(counts)==len(tests)
assert out[0]==[[0,1,2],n,1,n]
if '--details' in sys.argv:
 Path(f'details{n}.json').write_text(json.dumps(details))
X=zone(0,1);H=zone(1,0);Z=X&H;win=D([0,1,2])
star=[(t,c,F) for t,c,F,p,x,h in tests if p in A]
assert len(star)==n
for t,c,F in star:
 assert not t&X and xx in t&H and c<=Z and len(c&win)==4
 assert palette(F,G[xx]&Z)==labels
 assert all(palette(F,G[x]&Z)!=labels for x in X-Z)
 assert {x for x in W if palette(F,G[x]&Z)==labels}==t
assert len({canon(F,Z) for t,c,F in star})==n
assert len({canon(F,win) for t,c,F in star})==1
assert common({a,A[0],B[0]})=={xx}
print(json.dumps(dict(n=n,vertices=len(W),edges=sum(map(len,G))//2,chi=5,omega=4,systems=len(systems),contacts=len(tests),distance_checks=len(systems)**2,triple_stats=out,selected_exclusive=n,collapsed=1,obstruction='alternate triangle has one common neighbour'),indent=2))
