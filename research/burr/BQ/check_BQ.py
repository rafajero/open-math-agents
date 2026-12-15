"""Independent audit. Python 3.11+. Optional positional output CSV path."""
from pathlib import Path
from itertools import combinations,permutations
from collections import Counter
import csv,sys,io
out=io.StringIO(newline='')
writer=csv.writer(out,lineterminator='\n')
writer.writerow(('perfil','grupo','ordem','mascara','via','imagens','sem_reserva','chave'))
counts=Counter()
def local(N):
 V=range(N)
 forced={(0,1),(0,2),(2,1),(2,3)}|{(i,0) for i in range(3,N)}
 free=[e for e in combinations(V,2) if e not in forced and e[::-1] not in forced]
 for mask in range(1<<len(free)):
  E=forced|{(j,i) if (mask>>l)&1 else (i,j) for l,(i,j) in enumerate(free)}
  A={i for i in V if sum((i,j) in E for j in V)>=2}
  if not {0,1,2,3}<=A:continue
  def fit(p,A):
   for q,w,s,z in permutations([i for i in V if i!=p],4):
    if (p,q) in E and (p,z) in E and (w,q) in E and (w,s) in E and {p,q,w,s}<=A:
     return (p,q,w,s,z)
  p=fit(0,A)
  q=fit(1,A)
  bare=fit(0,set(V)) or fit(1,set(V))
  key=any((i,j) in E and ((i,1) in E or (i,2) in E) for i,j in permutations(A-{0,1,2},2))
  assert key==bool(p)
  if N==7:assert p or q
  via='p' if p else ('q' if q else 'fora')
  counts[N,via]+=1
  writer.writerow((f'T{N}.{mask}','curto',N,mask,via,' '.join(map(str,p or q or [])),int(bool(bare)),int(key)))
for N in range(5,8):local(N)
assert sum(counts.values())==5290 and counts[6,'fora']==6 and counts[7,'fora']==0
def family(k):
 N=2*k-2
 D=[{1,2},set(range(4,N)),{1}|set(range(3,N)),{0,1}]+[{0}|set(range(3,i)) for i in range(4,N)]
 assert min(map(len,D))==2 and all((j in D[i])!=(i in D[j]) for i,j in combinations(range(N),2))
 T=[(0,1),(2,1),(2,3)]+[(i,i-1) for i in range(4,k-1)]+[(0,k-1)]
 assert all(j in D[i] for i,j in T[:-1]) and D[0]<set(range(k-1))
 alt=[1,k-1]+list(range(2,k-1))+[k]
 assert len(set(alt))==k and all(alt[j] in D[alt[i]] for i,j in T)
 assert [i for i in range(k-1) if alt[i]!=i]==[0,1]
 for q,z in permutations(D[0],2):
  for w in set(range(N))-{0,q,z}:
   if q in D[w]: assert not (D[w]-{0,q,z,w})
 assert all(1 not in D[i] for i in range(4,N))
 writer.writerow((f'F{k}','familia',N,'','troca',' '.join(map(str,alt)),0,0))
for k in range(5,30):family(k)
data=out.getvalue().encode()
if len(sys.argv)==2:Path(sys.argv[1]).write_bytes(data)
else:assert Path(__file__).with_name('sample_BQ.csv').read_bytes()==data
print(sorted(counts.items()),'family',25,'profiles',sum(counts.values())+25)
