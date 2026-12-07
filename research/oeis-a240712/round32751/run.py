from pathlib import Path
from math import isqrt
import numpy as np,csv
from collections import Counter
D=Path(__file__).parent
prior={int(r['n']):r for r in csv.DictReader((D.parent/'round32750/tests.csv').open())}
def cap(q):
 if not len(q):return 0, set()
 q=q[np.lexsort((q,q%12))]
 runs=np.split(q,np.flatnonzero(np.diff(q)!=12)+1)
 return sum((len(a)+1)//2 for a in runs),{int(b) for a in runs if len(a)%2 for b in a[::2]}
x=np.arange(41000);P=x>=2
for f in range(2,isqrt(len(P))+1):
 if P[f]:P[f*f::f]=False
near=lambda k:np.roll(P,k)|np.roll(P,-k)
h6,h12=near(6),near(12);right=np.flatnonzero(P&h12)
rough=np.ones(len(x),bool)
for f in [2,3,5,7,11,13]:rough&=(x%f!=0)|(x==f)
anchors={g:np.flatnonzero(P[:-g]&P[g:])[:32] for g in (6,12)}
def center(n,g):
 b=anchors[g];b=b[b+g<=n]
 hits=b[P[2*n-b]&P[2*n-b-g]]
 return int(hits[0]) if len(hits) else 0
def budget(m,rounded=False):
 if not m:return True
 S=sum(m);F=sum(v*(v-1) for v in m)
 if rounded:S=sum(v-v%2 for v in m);F=sum((v+v%2)*(v+v%2-1) for v in m)
 a=max(1,(F+S-1)//S) if S else 1
 return 2*a*S-F>(len(m)-1)*a*(a+1)
def write(name,header,rows):
 with (D/(name+'.csv')).open('w') as f:
  w=csv.writer(f);w.writerow(header.split());w.writerows(rows)
rows=[]
for n in range(301,20301):
 q=right[np.searchsorted(right,(n+1)//2):np.searchsorted(right,3*n//2,'right')];p=2*n-q
 k=int(P[p].sum());kl=int(P[p[::2]].sum());u=~h6[p]
 old,critical=cap(q[u]);new,_=cap(q[u&rough[p]]);upper,_=cap(q[rough[p]])
 single=next((b for b in sorted(critical) if not rough[2*n-b]),0)
 assert kl<=k and new<=upper and new<=old and (not single or new<old)
 if n in prior:assert (old,k)==tuple(int(prior[n][s]) for s in ('teto','K'))
 g6,g12=center(n,6),center(n,12)
 rows.append([n,k,kl,old,new,upper,single,g6,g12])
write('targets','n K Kmin antigo refinado Cmax critico centro6 centro12',rows)
blocks=[]
for st in range(301,10301,100):
 keep=[r for r in rows[st-301:st-201] if prior[r[0]]['filtro']=='0' and r[1]<=r[3]]
 zeros=sum(int(prior[r[0]]['M'])==0 for r in keep)
 rest=[r for r in keep if not zeros or not(r[7] or r[8])]
 out=[]
 for parts in [1,5,10]:
  cells={}
  for r in rest:
   n=r[0];key=(0 if parts==1 else n%5 if parts==5 else (n-st)//10)
   cells.setdefault(key,[]).append(int(prior[n]['M']))
  out.extend([int(all(budget(m,rd) for m in cells.values())) for rd in (False,True)])
 blocks.append([st,zeros,len(keep),len(rest),*out])
write('blocks','inicio zeros antes depois ex1 env1 ex5 env5 ex10 env10',blocks)
for batch in (rows[:10000],rows[10000:]):
 print('range,old,retained,total,newly certified',batch[0][0],sum(r[1]>r[3] for r in batch),sum(r[1]>r[3] and r[2]>r[5] for r in batch),sum(r[2]>r[5] for r in batch),sum(r[2]>r[5] and r[1]<=r[3] for r in batch))
t=[r for r in rows[:10000] if prior[r[0]]['filtro']=='0' and r[1]==r[3]]
prev=[r for r in rows[:10000] if prior[r[0]]['filtro']=='0' and r[1]>r[3]]
print('ties',len(t),sum(bool(r[6]) for r in t),sum(r[1]>r[4] for r in t),'retained of 1339',sum(r[2]>r[5] for r in prev))
for z in (0,1):
 b=[r for r in blocks if bool(r[1])==bool(z)];print('blocks',len(b),np.sum(b,axis=0).tolist())
zeros=[r for r in rows[:10000] if prior[r[0]]['filtro']=='0' and r[1]<=r[3] and not int(prior[r[0]]['M'])]
print('zero filter',Counter(6 if r[7] else 12 if r[8] else 0 for r in zeros))
