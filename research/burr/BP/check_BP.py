"""Independent path enumeration for the L02 bounds. Python 3.11+."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import csv,sys,io
f=io.StringIO(newline='')
w=csv.writer(f,lineterminator='\n')
w.writerow(['perfil','grupo','k','mask','minimo','caminhos','testemunha','via'])
counts=Counter()
def verify(g,k,mask,E,N,low,exact=False):
 best=k
 cnt=0
 def walk(P):
  nonlocal best,cnt,witness
  if len(P)==k:
   cnt+=1
   if g=='connected':assert min(P)>=k-1
   loss=sum(i!=x for i,x in enumerate(P[:-1]))
   if loss<best:best=loss;witness=P
   return
  for v in (range(N) if not P else out[P[-1]]):
   if v not in P:walk(P+(v,))
 witness=None
 out=[sorted(y for x,y in E if x==i) for i in range(N)]
 assert all((i,i+1) in E for i in range(k-2))
 assert all(out[i] for i in range(k-1)) and max(out[k-2])<k-1
 walk(())
 assert cnt and best<=low and (not exact or best==low)
 counts[g]+=1
 w.writerow([f'{g}/{k}/{mask}',g,k,mask,best,cnt,'-'.join(map(str,witness)),'exato' if exact else 'limite'])
for r in range(3,7):
 rest=[(a,b) for a,b in combinations(range(r+1),2) if b!=a+1 and (r<6 or b!=r)]
 base={(x,x+1) for x in range(r-1)}|{(r,r-1)}
 if r==6:base.update((r,x) for x in range(r))
 for mask in range(1<<len(rest)):
  E=base|{(b,a) if mask>>j&1 else (a,b) for j,(a,b) in enumerate(rest)}
  if not any(a==r-1 for a,b in E):continue
  verify('insert' if r<6 else 'source',r+1,mask,E,r+1,r-2)
for k in range(5,10):
 r=k-1;n=k-4
 old=set(combinations(range(r),2))-{(n,n+2)}|{(n+2,n)}
 E=old|{(i,j) for i in range(r,2*r) for j in range(i)}
 verify('tournament',k,0,E,2*r,k-3,True)
 E=old|set(combinations(range(r,3*r),2))|{(r,n+2)}
 verify('connected',k,0,E,3*r,k-1,True)
data=f.getvalue().encode()
if len(sys.argv)==2:Path(sys.argv[1]).write_bytes(data)
else:assert data==Path(__file__).with_name('sample_BP.csv').read_bytes()
print(sum(counts.values()),dict(counts))
