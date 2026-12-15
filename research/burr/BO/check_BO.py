"""Test parameter inequalities only, not embeddings in a finite host."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import csv,io,sys
out=io.StringIO(newline='')
z=csv.writer(out,lineterminator='\n')
z.writerow(['perfil','grupo','c','t','b','d','pos','via'])
seen=set()
cnt=Counter()
def row(group,c,p,b,d,via):
 t=len(p)
 assert len(set(p))==t and min(p)>=1 and max(p)<c and b>=t
 pos='-'.join(map(str,p))
 name=f'{group}/{c}/{pos}/{b}/{d}'
 assert name not in seen
 seen.add(name)
 z.writerow([name,group,c,t,b,d,pos,via])
 cnt[group,via]+=1
def direct(group,c,p,b):
 t=len(p)
 j=2*t-1-(t-1)//2
 assert j==3*t//2
 if max(p)<=j+2:via='five'
 elif t==2 and max(p)<=6:via='six'
 else:via='fora'
 if via!='fora':
  assert max(p)-1<=2*b+2
  limit=j+2+(via=='six')
  for i in p:
   assert sum(q>=i for q in p)<=limit-(i-1)
  if via=='six':assert c-1>=3
 row(group,c,p,b,0,via)
for c in range(3,33):
 for p in combinations(range(1,c),2):direct('pair',c,p,2)
for t in range(3,9):
 j=3*t//2
 for last in [j+2,j+3]:
  for start in range(1,last-t+2):
   p=tuple(range(start,start+t-1))+(last,)
   for b in [t,2*t,4*t]:direct('multi',30,p,b)
for t in range(2,9):
 for terminal in [0,1]:
  T=t+terminal
  j=3*T//2
  for p in combinations(range(1,j+1),t):
   b=T
   ds=[1,2*(T+b)-1+terminal]
   active=[q-terminal for q in p]+([0] if terminal else [])
   c=4*T+2-terminal
   N=(c+2*(T+len(ds)+b)-3)//2
   req=active+[q-terminal for q in ds]
   assert all(c+i+2*sum(q>=i for q in req)<=2*N+3 for i in req)
   assert all(i+sum(q>=i for q in active)<=j+1-terminal for i in active)
   row('mixed',c+terminal,p,b,len(ds),'atEnd' if terminal else 'many')
csvdata=out.getvalue().encode()
if len(sys.argv)==2:Path(sys.argv[1]).write_bytes(csvdata)
else:assert Path(__file__).with_name('sample_BO.csv').read_bytes()==csvdata
print(len(seen),dict(cnt),sum(n for (_,v),n in cnt.items() if v=='fora'))
