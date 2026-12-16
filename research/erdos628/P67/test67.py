from family67 import graph,family
from model import vertices
from itertools import combinations
from collections import Counter
from math import comb
from pathlib import Path
import json
def bits(S):
 return sum(1<<v for v in S)
def census(G):
 N=[bits(s) for s in G];L=family(G)
 def cmn(tup):
  b=(1<<len(G))-1
  for i in tup:b &= N[i]
  return b
 allR=[(bits(Q),bits(D)) for Q,D in L.items()]
 rows={};ct=Counter()
 for Q,D in L.items():
  q=bits(Q);d=bits(D);m=len(D)
  assert all(N[i]&d==0 for i in D)
  if m<5:
   ct['too_small']+=1
   rows[Q]=[];continue
  ct['large']+=1
  ct['candidates']+=comb(m,5)
  tests={}
  for r,a in allR:
   k=2+(r&q).bit_count();s=a&d
   if s.bit_count()>k:tests[s]=min(k,tests.get(s,5))
  ok=[]
  for b in combinations(sorted(D),5):
   if cmn(b)!=q:continue
   ct['recover']+=1
   B=bits(b)
   if all((B&s).bit_count()<=k for s,k in tests.items()):ok.append(b)
  rows[Q]=ok
  ct['filtered']+=len(ok)
  ct['surviving_triangles']+=int(bool(ok))
 ct['triangles']=len(L);ct['empty']=len(L)-ct['surviving_triangles']
 return rows,ct
from functools import lru_cache
def col(N,U,k):
 if not U:return True
 if not k:return False
 if k==1:return all(not U&N[i] for i in vertices(U))
 while True:
  small=bits(i for i in vertices(U) if (N[i]&U).bit_count()<k)
  if not small:break
  U ^= small
  if not U:return True
 vs=list(vertices(U))
 def visit(V,C):
  if not V:return True
  def options(i):return [j for j,c in enumerate(C) if not(N[i]&c)]
  i=min(vertices(V),key=lambda i:(len(options(i)),-(N[i]&V).bit_count()))
  for j in options(i):
   if visit(V^(1<<i),C[:j]+[C[j]|(1<<i)]+C[j+1:]):return True
  if len(C)<k:return visit(V^(1<<i),C+[1<<i])
  return False
 return visit(U,[])
def priced(G,Q,opts):
 N=[bits(S) for S in G];q=bits(Q)
 @lru_cache(None)
 def paint(X,k):return col(N,X,k)
 @lru_cache(None)
 def check(A):
  Y=((1<<len(G))-1)^q
  for v in A:Y &= N[v]
  return paint(Y,5-len(A))
 # The empty trace is checked by the explicit five-colouring in model.py
 # or separately using col on W-Q for the small synthetic test.
 hist=Counter();keep=[]
 for B in opts:
  for j in (5,4,3,2,1):
   if not all(check(A) for A in combinations(B,j)):
    hist[j]+=1;break
  else:keep.append(B)
 return keep,hist
