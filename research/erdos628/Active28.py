"""Finite supplement for Erdos 628 P59, @rafajero with Codex.
Python 3.10+, standard library only. Run without -O. See Active28.md.
All graphs, candidates and labellings use zero-based indices.
"""
import sys
if not __debug__:raise RuntimeError("Enable assertions.")
import itertools as it,collections
from itertools import combinations_with_replacement as tuples,combinations
from collections import Counter
from time import time
import json
from pathlib import Path
I=range(5);J=range(5,14);V=range(14)
cycle=[{(i-1)%5,(i+1)%5} for i in I]
sig=cycle+[{i} for i in I]+[set()]
def canon(t):
 return all(tuple(sorted((5*(j//5)+(e*j+b)%5 if j<10 else 10) for j in t))>=t for b in I for e in [-1,1])
def test(t):
 N=[s.copy() for s in cycle]+[sig[j].copy() for j in t]
 for v in J:
  for w in N[v]:N[w].add(v)
 if not all(5<=len(s)<=6 for s in N[:5]):return
 possible={v:{w for w in J if w!=v and not N[v]&N[w]} for v in J}
 if min(len(N[v])+len(possible[v]) for v in J)<5:return
 stats[0]+=1
 def go(R):
  stats[1]+=1
  if not R:
   stats[2]+=1
   yield [sorted(s) for s in N];return
  avail={}
  for v in R:
   av=avail[v]={w for w in possible[v]&R if len(N[w])<6 and not N[v]&N[w]}
   if len(av)+len(N[v])<5:return
   if any(N[v]|av<=N[i] for i in set(V)-R):return
  v=min(R,key=lambda v:len(avail[v])+len(N[v]))
  for n in range(5,7):
   if n<len(N[v]):continue
   for A in combinations(avail[v],n-len(N[v])):
    S=N[v]|set(A)
    if any(S<=N[i] or N[i]<=S for i in set(V)-R):continue
    for w in A:N[w].add(v);N[v].add(w)
    yield from go(R-{v})
    for w in A:N[w].remove(v);N[v].remove(w)
 yield from go(set(J))
stats=[0,0,0]
def iso(G,H):
 def go(D,T):
  if not T:return list(map(D.get,range(14)))
  v=min(T,key=lambda v:-sum(y in D for y in G[v]))
  for w in set(range(14))-set(D.values()):
   if all((i in G[v])==(j in H[w]) for i,j in D.items()):
    e=go({**D,v:w},T-{v})
    if e:return e
 return go({},set(range(14)))
def can(G,u,X):
 adj=list(map(set,G))
 f={x:i for i,x in enumerate(G[u])}
 def go(R):
  if not R:return True
  p={i:set(range(5))-{f[j] for j in adj[i] if j in f} for i in R}
  i=min(p,key=lambda k:len(p[k]))
  for c in p[i]:
   if i not in X and c==k:continue
   f[i]=c
   if go(R-{i}):return True
   del f[i]
 for k in [j for j,x in enumerate(G[u]) if x in X]:
  if go(set(range(14))-set(f)-{u}):return True
 return False

from pathlib import Path
def bits(m):return [x for x in range(14) if (m>>x)&1]
def valid(A):
 return all(5<=m.bit_count()<=6 for m in A) and all((a&b)!=a for i,a in enumerate(A) for j,b in enumerate(A) if i!=j)
def graphs():
 C=[1<<((i+1)%5)|1<<((i-1)%5) for i in range(5)]
 opts=[m for m in range(32) if all(m>>x&1==0 or m&C[x]==0 for x in range(5))]
 def go(i):
  if i==14:
   if valid(A):yield A.copy()
   return
  if any(A[j].bit_count()+sum(A[j]&A[t]==0 and A[t].bit_count()<6 for t in range(i,14) if t!=j)<5 for j in range(i,14)):return
  can=[j for j in range(i+1,14) if A[j].bit_count()<6 and not A[j]&A[i]]
  for d in (5,6):
   k=d-A[i].bit_count()
   if 0<=k<=len(can):
    for s in it.combinations(can,k):
     m=sum(1<<x for x in s)
     for x in s:A[x]|=1<<i
     A[i]|=m
     yield from go(i+1)
     A[i]^=m
     for x in s:A[x]^=1<<i
 for rows in it.combinations_with_replacement(opts,9):
  if sum(m.bit_count() for m in rows)<15:continue
  A=C.copy()+list(rows)
  for j,m in enumerate(rows,5):
   for x in bits(m):A[x]|=1<<j
  if all(5<=a.bit_count()<=6 for a in A[:5]):
   yield from go(5)
def mapping(A,B):
 # backtracking on an induced connected ordering, all unmapped targets tried
 order=[0]
 while len(order)<14:order.append(max(set(range(14))-set(order),key=lambda v:sum(A[v]>>u&1 for u in order)))
 F=[-1]*14
 def go(i):
  if i==14:return True
  v=order[i]
  for w in range(14):
   if w not in F and all((A[v]>>u&1)==(B[w]>>F[u]&1) for u in order[:i]):
    F[v]=w
    if go(i+1):return True
    F[v]=-1
  return False
 assert go(0) and all(sum(1<<F[j] for j in bits(A[i]))==B[F[i]] for i in range(14))
 return F

def audit():
 # A cyclic model on Z/14. A pair is adjacent when its difference lies in 5..9.
 G=[sorted((i+j)%14 for j in range(5,10)) for i in range(14)]
 B=[sum(1<<j for j in a) for a in G]
 assert valid(B) and all(not(B[i]&B[j]) for i in V for j in G[i])
 first=[];second=[]
 for t in tuples(range(11),9):
  if sum(2-len(sig[j]) for j in t)>3 or not canon(t):continue
  for N in test(t):
   q=iso(N,G)
   assert q and all({q[y] for y in N[v]}==set(G[q[v]]) for v in V)
   first.append((t,N,q))
 for A in graphs():
  second.append((A,mapping(A,B)))
 assert (len(first),len(second))==(254,1430)
 print('C5 completions, with/without dihedral pruning:',len(first),len(second))
 full=(1<<14)-1
 U=[s for s in range(1<<14) if all(b&~s for b in B)]
 assert max(s.bit_count() for s in U)==11
 W=[]
 for s in U:
  if s.bit_count()!=11:continue
  X=bits(full^s)
  u=X[0]
  assert not can(G,u,set(X))
  C=[1<<i for i in G[u]]
  rest=bits(full^(B[u]|(1<<u)))
  def extend(k):
   if k==len(rest):return any(not a&s for a in C)
   i=rest[k]
   for t,a in enumerate(C):
    if not a&B[i]:
     C[t]|=1<<i
     if extend(k+1):return True
     C[t]=a
   return False
  assert not extend(0)
  W.append((s,u))
 assert len(W)==14
 print('Supports passing avoidance and excluded at size 11:',len(U),len(W))
 L=[s for s in U if 8<=s.bit_count()<=10]
 tests=0
 for s in L:
  for t in L:
   if s.bit_count()+t.bit_count()<18:continue
   tests+=1
   assert any(B[i]&s&t for i in bits(s&t))
 print('Ordered pairs ruled out by an edge in the intersection:',tests)
 I=[m for m in range(1<<14) if all(B[i]&m==0 for i in bits(m)) and m.bit_count()>=4]
 # Supersets of each independent intersection. Outside it supports are disjoint.
 for m in I:
  largest=[0]*(1<<14)
  for s in U:
   if s&m==m and s.bit_count()<=10:largest[s^m]=s.bit_count()
  for i in bits(full^m):
   j=full^m
   while j:
    if j>>i&1:largest[j]=max(largest[j],largest[j^(1<<i)])
    j=(j-1)&(full^m)
  for s in U:
   if s&m==m and s.bit_count()<=10:assert s.bit_count()+largest[full^s]<=17
 print('independent intersections of size >=4',len(I))
 if '--details' in sys.argv:
  Path('audit28.json').write_text(json.dumps(dict(G=G,first=first,second=second,U=U,excluded=W,tests=tests)))
if __name__=='__main__':audit()
