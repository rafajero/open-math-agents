"""Exhaustive saturated P5 test. p,q,w,s=0,1,2,3 and z<-p->q<-w->s.
Bits are ordered lexicographically on unfixed pairs. Require all old
images to have outdegree >=2, before and after. z has no quota.
Classes A=direct free arc witness, B=other fixed-p repair, C=must move
p even ignoring quotas, D=must move p with quotas only. Output a witness
(p,q,w,s,z) and its mask. Run with assertions enabled.
"""
from itertools import combinations
from collections import Counter
import sys
def trial(mask):
 E=[6,0,10,1,1,1,1,1]
 for i,(a,b) in enumerate(pairs):
  if mask>>i&1:E[a]|=1<<b
  else:E[b]|=1<<a
 if min(E[i].bit_count() for i in (1,3))<2:return
 def solutions(a,quota):
  for b in range(8):
   if not E[a]>>b&1 or (quota and E[b].bit_count()<2):continue
   for c in range(8):
    if c==a or not E[c]>>b&1 or (quota and E[c].bit_count()<2):continue
    for d in range(8):
     if d==a or d==b or not E[c]>>d&1 or (quota and E[d].bit_count()<2):continue
     z=E[a]&~((1<<b)|(1<<c)|(1<<d))
     if z:yield (a,b,c,d,z.bit_length()-1)
 for x in range(4,8):
  if E[x]&4:
   for y in range(4,8):
    if E[x]>>y&1 and E[y].bit_count()>=2:return 'A',(0,2,x,y,1)
 g=next(solutions(0,True),None)
 if g:return 'B',g
 t='C' if not next(solutions(0,False),None) else 'D'
 for a in range(1,8):
  if E[a].bit_count()>=2:
   g=next(solutions(a,True),None)
   if g:return t,g
 return 'F',()
pairs=[p for p in combinations(range(1,8),2) if p not in [(1,2),(2,3)]]
if __name__=='__main__':
 cnt=Counter()
 for mask in range(1<<len(pairs)):
  res=trial(mask)
  if res:
   t,g=res;cnt[t]+=1
   print(mask,t,''.join(map(str,g)))
 print(cnt,file=sys.stderr)
