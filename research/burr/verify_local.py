"""Burr P02.1.4-L02. Run with Python 3, assertions on.
First print 1408 admissible P4 trials (occupant, orbit, parent priority).
Then test z<-p->q<-w->s on 8 vertices. The initial p,q,w,s = 0,1,2,3
has no extension even after changing any two old images, for each of
64 completions. A free arc x->y gives (p,q,w,s,z)=(0,2,x,y,1).
This refutes a local repair rule for this placement only.
"""
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()) as out:
 """Exhaustive labelled test of a single saturated group step.
 T has path z-p-q-w, z pending and p->z. p,q,w fixed initially at 0,1,2.
 Test both directions on pq and qw. The chord p->w occupies a place.
 The quota for each old vertex is d=outdegree_T(p), as in State.
 Every assignment to the remaining pairs gives a labelled tournament.
 """
 import itertools as I,json,collections
 cnt=collections.Counter()
 def trial(u,v,bits):
  E={(0,2),(3,0),(4,0),(5,0),(0,1) if u else (1,0),(1,2) if v else (2,1)}
  for i,j in I.combinations(range(6),2):
   if (i,j) not in E and (j,i) not in E:
    E.add((i,j) if bits&1 else (j,i));bits>>=1
  d=1+u
  good={i for i in range(6) if sum(a==i for a,b in E)>=d}
  if not {0,1,2}<=good:return 'excluded',[]
  def ok(a,b,c):
   return ((a,b) in E)==bool(u) and ((b,c) in E)==bool(v)
  def free(a,b,c):
   return next((y for y in range(6) if y not in (a,b,c) and (a,y) in E),None)
  assert ok(0,1,2) and free(0,1,2)==None
  for a,b,c in sorted(I.permutations(good,3),key=lambda t:(t[0]!=0,t[1]!=1)):
   z=free(a,b,c)
   if ok(a,b,c) and z!=None:
    return ('occupant' if a==0 and b==1 else 'fixed_parent' if a==0 else 'new_parent'),[a,b,c,z]
  for a,b,c in I.permutations(range(6),3):
   z=free(a,b,c)
   if ok(a,b,c) and z!=None:return 'quota_only',[a,b,c,z]
  raise AssertionError()
 for u,v,bits in I.product(range(2),range(2),range(512)):
  t,g=trial(u,v,bits);cnt[t]+=1
  print(json.dumps([u,v,bits,t,g]))
 print(cnt,file=__import__('sys').stderr)
import itertools as I,json,collections
cnt=collections.Counter()
for line in out.getvalue().splitlines():
 u,v,bits,t,g=json.loads(line)
 if t=='excluded':continue
 E={(0,2),(3,0),(4,0),(5,0),(0,1) if u else (1,0),(1,2) if v else (2,1)}
 for j,ab in enumerate(sorted((a,b) for a in range(3) for b in range(3,6) if a>0)+[(3,4),(3,5),(4,5)]):
  a,b=ab
  E.add(ab if bits>>j&1 else (b,a))
 d=1+u
 good={i for i in range(6) if sum(a==i for a,b in E)>=d}
 def ok(a,b,c):
  return ((a,b) in E)==bool(u) and ((b,c) in E)==bool(v)
 a,b,c,z=g
 assert len(set(g))==4 and {a,b,c}<=good and ok(a,b,c) and (a,z) in E
 C=set(range(3))
 X={a for a,b,c in I.permutations(C) if ok(a,b,c)}
 val=None
 for l in range(1,len(X)+1):
  for Y in I.combinations(sorted(X),l):
   cap=max(sum((i,j) in E for j in C-set(Y)) for i in Y)
   if l<=2*(d-cap):
    assert any((i,j) in E for i in Y for j in range(3,6))
    val=[Y,cap]
 allmoves=[(a,b,c) for a,b,c in I.permutations(good,3) if ok(a,b,c) and any((a,z) in E for z in set(range(6))-{a,b,c})]
 parent=next((a for a,b,c in allmoves if b==1 and c==2 and sum((a,j) in E for j in [1,2])<sum(i==a for i,j in E)),None)
 changes=min(sum(x!=y for x,y in zip(s,range(3))) for s in allmoves)
 res='occupant' if t=='occupant' else 'orbit' if val else 'parent' if parent!=None else 'other'
 cnt[(res,changes)]+=1
 print(json.dumps([u,v,bits,res,val,changes,parent]))
print(cnt,file=__import__('sys').stderr)
from itertools import permutations,combinations
import json
def run():
 for mask in range(64):
  E={(0,1),(0,2),(3,0),(2,1),(2,3),(1,3)}|{(i,j) for i in range(4,8) for j in (0,2)}|{(j,i) for i in range(4,8) for j in (1,3)}
  for i,(u,v) in enumerate(combinations(range(4,8),2)):
   E.add((u,v) if mask>>i&1 else (v,u))
  assert all(sum(x==i for x,y in E)>=2 for i in range(8))
  good=[]
  for a,b,c,d in permutations(range(8),4):
   if {(a,b),(c,b),(c,d)}<=E and any((a,y) in E for y in set(range(8))-{a,b,c,d}):
    good.append((a,b,c,d))
  minimum=min(sum(i!=x for i,x in enumerate(g)) for g in good)
  assert minimum==3 and all(set(g)!=set(range(4)) for g in good)
  x,y=(4,5) if mask&1 else (5,4)
  assert (0,2,x,y) in good and (0,1) in E
  yield [mask,minimum,len(good),[0,2,x,y,1]]
for row in run(): print(json.dumps(row))
