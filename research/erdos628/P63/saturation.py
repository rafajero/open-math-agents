"""Erdos 628 P63. Reproducible local obstruction test. Python 3.10+.
This is a 5-chromatic graph, not a counterexample to Tihany.
The program describes the graph by clique sums, without allocating its
millions of triangles. Each component is checked on its own.
The P57 seed and the rank checks from P62 are reused here.
"""
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
import json, sys
n=int(sys.argv[1]) if len(sys.argv)>1 else 25
assert n>=3 and __debug__
labels=set(range(5))
P=json.loads(Path('local14.json').read_text())
G=[]
def vert():
 G.append(set())
 return len(G)-1
def join(x,A):
 for y in A:
  assert x!=y
  G[x].add(y)
  G[y].add(x)
def common(T):
 return set.intersection(*(G[x] for x in T))
def proper(c,S):
 return all(c[x] in labels and all(c[x]!=c[y] for y in G[x]&S) for x in S)
def copy14():
 v=[vert() for _ in range(14)]
 for i,d in enumerate(P):join(v[i],[v[j] for j in d['neighbors']])
 return v
R=set(copy14())
a,b=vert(),vert()
K={a,b}
join(a,R|{b})
join(b,R)
u=0
x=1
assert P[u]['colors'][x]==0
# A Mycielski C5 and a universal neighbour for each ordered pair.
gad=[]
cyc=[0,1,0,1,2]
for i,j in permutations(range(5),2):
 v=next(t for t in sorted(G[u]&R) if P[u]['colors'][t]==j)
 c=[vert() for _ in range(5)]
 d=[vert() for _ in range(5)]
 join(u,c+d)
 join(v,d)
 for k in range(5):
  join(c[k-1],[c[k]])
  join(d[k],[c[k-1],c[(k+1)%5]])
 gad.append((v,c,d,i,j))
# For each pair of retained colours, force chi(D union K)=5 using
# a Mycielski K4. It uses a,b,u,v as original vertices and reuses
# two old vertices of R as the copies of u,v. No new common vertex of K.
rank5=[]
for j,i in combinations(range(5),2):
 v=9+i
 dv=9+j
 du=next(t for t in sorted(G[v]&R) if P[u]['colors'][t]==j)
 da,db,w=vert(),vert(),vert()
 join(da,[b,u,v,w])
 join(db,[a,u,v,w])
 join(w,[du,dv])
 rank5.append((i,j,v,da,db,du,dv,w))
parts={}
for t in sorted(R):
 for h in (a,b):
  if (t,h)!=(x,a):
   parts[t,h]=copy14()
   for p in parts[t,h]:join(p,[t,h])
A=[vert() for _ in range(n)]
B=[vert() for _ in range(4)]
C=[vert() for _ in range(n)]
for p in A+B+C:join(p,[x,a])
for y,z in zip(A,C):join(y,B+[z])
W=set(range(len(G)))
def fill(c,special=False):
 for v,r,d,i,j in gad:
  pool=sorted(labels-({i,j} if special else {c[u],c[v]}))
  for k,l in enumerate(cyc):c[r[k]]=c[d[k]]=pool[l]
 for i,j,v,da,db,du,dv,w in rank5:
  c[w]=i if special else min(labels-{c[du],c[dv]})
  for r,h in [(da,b),(db,a)]:
   c[r]=j if special else min(labels-{c[h],c[u],c[v],c[w]})
 for (t,h),pts in parts.items():
  pool=sorted(labels-{c[t],c[h]})
  for i,p in enumerate(pts):c[p]=pool[int(i>=7)]
 pool=sorted(labels-{c[x],c[a]})
 for y in A:c[y]=1 if special else pool[0]
 for y in B:c[y]=3 if special else pool[1]
 for y in C:c[y]=2 if special else pool[1]
c=[-1]*len(W)
for t in R:c[t]=int(t>=7)
c[a]=2
c[b]=3
fill(c)
assert proper(c,W)
assert common(K)==R
edges={(i,j) for i in W for j in G[i] if i<j}
faces={(i,j,k) for i,j in edges for k in common((i,j)) if j<k}
assert all(not common((*t,q)) for t in faces for q in common(t))
assert all(j in G[i] for i,j in combinations([a,b,u,9],2))
chosen={}
def certify(T,F,H):
 T=tuple(sorted(T))
 assert T in faces and T not in chosen and len(H)==5
 assert proper(F,W-set(T)) and H<=common(T) and common(H)==set(T)
 assert {F[q] for q in H}==labels
 chosen[T]=(F,H)
for t in sorted(R):
 F=[-1]*len(W)
 for j,k in enumerate(P[t]['colors']):F[j]=-1 if k is None else k
 fill(F,t==u)
 certify(K|{t},F,G[t]&R)
 if t==u:f=F
def D(s):
 return {w for w in W-K if w==u or f[w] not in s}
def zone(i,j):
 return {w for w in W-K if w==u or (f[w]!=i and (w in R or f[w]!=j))}
def can(S,k):
 used={}
 def rec(A,m):
  if not A:return True
  def taken(z):return {used[q] for q in G[z] if q in used}
  z=max(A,key=lambda q:(len(taken(q)),len(G[q]&S)))
  for t in set(range(min(k,m+1)))-taken(z):
   used[z]=t
   if rec(A-{z},max(m,t+1)):return True
   del used[z]
  return False
 return rec(S,0)
for v,r,d,i,j in gad:
 q=set(r+d+[u,v])
 assert q<=zone(i,j) and not can(q,4)
 assert q-{v}<=D({i,j}) and not can(q-{v},3)
for i,j,v,da,db,du,dv,w in rank5:
 d=D(labels-{i,j})|K
 test={a,b,u,v,da,db,du,dv,w}
 assert test<=d and len(test)==9 and not can(test,4)
for s in combinations(range(5),3):
 assert not can(D(s)&R,2) or any(G[t]&G[u]&D(s) for t in G[u]&D(s))
for (t,h),pts in parts.items():
 for k,p in enumerate(pts):
  F=c[:]
  for j,w in enumerate(pts):F[w]=P[k]['colors'][j] if j!=k else -1
  certify({t,h,p},F,G[p]&set(pts))
star=[]
for y,z in zip(A,C):
 F=c[:]
 for q in A:F[q]=4
 for q in C:F[q]=0
 F[z]=4
 for j,w in enumerate(B):F[w]=j
 certify({a,x,y},F,set(B+[z]))
 star.append(F)
assert all(len(set(v)-set(t))<=len(H-J) for t,(F,H) in chosen.items()
           for v,(L,J) in chosen.items())
# Every triangle of the core lacking a certificate receives five
# separate balanced complete 4-partite blocks of order 28 glued
# exactly along that triangle. A weak edge is repaired by one block.
# No block contains the entire base edge. Blocks have no cross edges.
panels=sorted(faces-chosen.keys())
weak=sorted(e for e in edges if len(common(e))<14)
assert all(not (K<=set(t)) for t in panels+weak)
blocks=[(t,5) for t in panels]+[(e,1) for e in weak]
cover=Counter()
for t,m in blocks:
 for e in combinations(t,2):cover[e]+=m
def degree(e):
 return len(common(e))+14*cover[e]
assert min(map(degree,edges))==degree((a,b))==14
assert all(len(common(t))+(35 if t in panels else 0)>=5 for t in faces)
assert all(len(common(t))==5 for t in chosen)
# Exhaustive block verification. The first vertex of each of the first
# s parts is identified with the respective old vertex, s=2 or s=3.
L=set(range(28))
adj=[{v for v in L if v//7!=w//7} for w in L]
be=[(i,j) for i in L for j in adj[i] if i<j]
bt=[(i,j,k) for i,j in be for k in adj[i]&adj[j] if j<k]
assert len(be)==294 and len(bt)==1372
assert all(len(adj[i]&adj[j])==14 for i,j in be)
assert all(len(adj[i]&adj[j]&adj[k])==7 for i,j,k in bt)
assert all(not (adj[i]&adj[j]&adj[k]&adj[q]) for i,j,k in bt for q in adj[i]&adj[j]&adj[k])
# For every partial boundary colouring of a block, extending its
# distinct labels by part works. In particular f and all old certificates
# extend. The star colourings can take exactly the SAME labels on all
# new vertices, despite the varying colour of z.
def extension(boundary,opposite=None):
 for cs in permutations(range(5),4):
  if opposite is not None and cs[-1]!=opposite:continue
  if all(all(cs[i] not in S for i in range(4) if i!=j) for j,S in enumerate(boundary)):
   return cs
 raise AssertionError(boundary)
def frozen(t):
 return [frozenset(F[w] for F,y in zip(star,A) if w not in (a,x,y)) for w in t]
cache={}
for t,m in blocks:
 key=tuple(frozen(t))
 if key not in cache:cache[key]=extension(key)
 if len(t)==3:
  for h in range(5):assert extension([set()]*3,h)[3]==h
# A new certificate for each OLD triangle t in panels: delete t,
# use c on the rest of the core and colour the five attached blocks
# with opposite labels 0..4, respectively. Use a distinct opposite
# vertex per block. These representatives see precisely t in common.
# For other blocks keep a fixed extension of c, restoring old colours
# temporarily before deleting t. Distances to all other certificates
# are automatic because these five vertices occur nowhere else.
for t in panels:
 assert len(set(t))==3 and proper(c,W-set(t))
for t,m in blocks:
 for F in (c,f):
  key=tuple(frozenset([F[w]]) if F[w]!=-1 else frozenset() for w in t)
  if key not in cache:cache[key]=extension(key)
# The selected n rotations all have their five new representatives in
# D union {a}. Check distinct traces after erasing a. In the model the
# new opposite vertices all lie in D. The attached part labels are
# recorded only on them, enough to distinguish the new traces.
def canon(F,S):
 mp={}
 return tuple(mp.setdefault(F[w],len(mp)) for w in sorted(S))
win=D({0,1,2})
Z=D({0,1})
assert len({canon(F,win) for F in star})==1
assert len({canon(F,Z) for F in star})==n
for y,z,F in zip(A,C,star):
 assert common((x,y,z))=={a} and z not in win and set(B)<=win
 assert G[z]&set(A)=={y} and not (G[y]&set(A))
 assert {w for w in W if {F[q] for q in G[w]&Z}==labels}=={a,x,y}
 assert x in zone(1,0) and {a,x,y}.isdisjoint(zone(0,1))
 assert len(set(F[w] for w in win))>=4
 for t in [(a,x,z),(a,y,z),(x,y,z)]+[(a,y,q) for q in B]:
  assert tuple(sorted(t)) in panels or tuple(sorted(t)) in chosen
# Old x,y,z exhaust omitted colours under f. Every attached opposite
# vertex therefore has f-colour outside {0,1,2}. For each rotation the
# five opposite points are rainbow on its own colouring and monochrome
# in the colourings for all other rotations. This also distinguishes
# them from the original collapsed trace, with uniform new colours.
probes=[]
for i,(y,z) in enumerate(zip(A,C)):
 t=tuple(sorted((x,y,z)))
 assert t in panels and {f[w] for w in t}=={0,1,2}
 assert len(common(t))+35==36
 assert {f[q] for q in (x,y,z)}=={0,1,2}
 vcols=[]
 for k,(yr,zr) in enumerate(zip(A,C)):
  tr=tuple(sorted((x,yr,zr)))
  normal=extension([{c[w]} for w in tr])[-1]
  vcols.extend(range(5) if i==k else [normal]*5)
 probes.append(vcols)
assert len({canon(q,range(5*n)) for q in probes})==n
# Count realized exact blockers from the original contacts. In an
# attachment, a new vertex has neighbours in at most three points of
# the core. Properness on W minus T rules out every extra blocker.
scores=Counter()
contacts=Counter()
for t,(F,H) in chosen.items():
 if len(set(t)&K)!=1:continue
 v,=set(t)&R
 contacts[v]+=1
 if u in t:continue
 i,j=[f[w] for w in t if w not in K]
 assert i!=j and H<=D({i,j})
 assert {w for w in W if {F[q] for q in G[w]&D({i,j})}==labels}==set(t)
 scores[i,j]+=1
 scores[j,i]+=1
assert min(2*(sum(contacts.values())-contacts[w]) for w in R)>=494
assert sum(scores.values())>=494
# Every triangle of the core using three omitted colours is blocked
# exactly on the complement, using a certified colouring of its deletion.
# Check in particular the projected triples from both kinds of contacts.
triples=Counter()
for tr in faces:
 if (K|{u}).isdisjoint(tr):
  colours=tuple(sorted(f[w] for w in tr))
  assert len(set(colours))==3
  assert all(w in K|{u} or f[w] not in colours for w in common(tr))
  triples[colours]+=1
transfers=Counter()
for t,(F,H) in chosen.items():
 if len(set(t)&K)!=1 or u in t:continue
 for w in H-{u}:
  q=tuple(sorted((set(t)-K)|{w}))
  assert q in faces and len(common(q)&K)==1
  transfers[q]+=1
assert max(transfers.values())<=2 and len(transfers)>=433
rot=Counter(tuple(sorted(f[w] for w in q)) for q in transfers)
assert max(rot.values())>=44
if '--details' in sys.argv:
 certs=[]
 for t in sorted(faces):
  key='chosen' if t in chosen else 'attached'
  v=set(t)
  idx=next((i for i,(y,z) in enumerate(zip(A,C)) if v=={x,y,z}),None)
  certs.append([list(t),len(common(t)),len(common(t))+(0 if key=='chosen' else 35),key,idx])
 Path('core'+str(n)+'.json').write_text(json.dumps(certs))
summary=dict(n=n,core=len(W),blocks=sum(m for t,m in blocks),vertices=len(W)+sum(m*(28-len(t)) for t,m in blocks),
 edges=len(edges)+sum(m*(294-(3 if len(t)==3 else 1)) for t,m in blocks),
 triangles=len(faces)+sum(m*(1372-int(len(t)==3)) for t,m in blocks),
 chi=5,omega=4,min_common_edge=14,min_common_triangle=5,
 original_systems=len(chosen),all_core_triangles_with_system=len(faces),
 private=n,collapsed=1,rotated=n,common_after_rotation=36,
 score_lower=sum(scores.values()),by_pair=[(i,j,scores[i,j]) for i,j in permutations(range(5),2)],
 transfer_count=sum(transfers.values()),distinct_rotations=len(transfers),
 triple_counts=[(list(q),triples[q],rot[q]) for q in combinations(range(5),3)],
 ranks_checked=dict(X5=20,Z4=10,D3=10,D_with_K5=10),
 uniform_lower=min(2*(sum(contacts.values())-contacts[w]) for w in R),
 limitation='No synchronized certificates for triangles not wholly in the core. Chromatic number is 5.')
print(json.dumps(summary,indent=2))
