from pathlib import Path
import json,sys,itertools
from functools import lru_cache
from collections import Counter
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'R24159'))
from refine import branches,bound,bounds
from generate56 import records
V=tuple(range(11));U=set(range(4,16))
def hist(bad,kmax=8):
 ds=tuple(sorted(bad))
 # A proper prefix must have at least one outgoing arc under strong connectivity.
 @lru_cache(None)
 def search(i,k,s,ext):
  if i==len(ds):return () if k==20 and s==190 and ext else None
  d=ds[i]
  for t in range(min(20-k,kmax if d in (4,15) else 20)+1):
   j=k+t;a=s+d*t
   if a+(20-j)*15<190 or a+(20-j)*d>190:continue
   if j and a<j*(j-1)//2+int(j<20):continue
   r=search(i+1,j,a,ext or (t>0 and d in (4,15)))
   if r is not None:return (t,)+r
  return None
 ans=search(0,0,0,False)
 return None if ans is None else [(d,t) for d,t in zip(ds,ans) if t]
H=lru_cache(None)(hist)
def rows():
 for n,e,k,_ in records('pivots.jsonl'):
  if n==11:yield e,k
 for e,k,*_ in map(json.loads,open(p.parent/'R24159/cases.jsonl')):yield e,k
def run():
 tally=Counter()
 with open(p/'degrees.jsonl','w') as out:
  for e,k in rows():
   m=11-len(k);E=list(map(tuple,e))+[(t//2,m+j) if t%2 else (m+j,t//2) for j,t in enumerate(k)]
   cuts=[branches(x,V,E) for x in V];a=[tuple(bounds.get(f,(100,None))[0] for f in fs) for fs in cuts]
   def bad(a):return tuple(sorted(U-{d for l,r in a for d in range(max(4,r),min(16,20-l))}))
   b=bad(a);h=H(b)
   if h is None:state='old';full=a
   else:
    full=[tuple(map(bound,fs)) for fs in cuts];h=H(bad(full));state='refined' if h is None else 'open'
   print(json.dumps([e,k,a,b,full,bad(full),h,state],separators=(',',':')),file=out);tally[len(k),state]+=1
 print(tally)
if __name__=='__main__':run()
