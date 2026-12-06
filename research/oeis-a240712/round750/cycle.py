"""One difference per experiment; range queries over a 4096-index block."""
import numpy as np,csv,json
from pathlib import Path
from math import isqrt
D=Path(__file__).parent
A,B=10001,14096
N=2*B+1100
x=np.arange(N);P=x>=2
for r in range(2,isqrt(N)+1):
 if P[r]:P[r*r::r]=False
def ep(P,g):return P&(np.roll(P,g)|np.roll(P,-g))
a,b=ep(P,6),ep(P,12);L=a&~b;R=b&~a
levels=(5,13,31,61)
def screen(z):
 s=x>=2
 for r in np.flatnonzero(P[:z+1]):s&=(x%r!=0)|(x==r)
 return ep(s,6)
masks=[screen(z) for z in levels];log=[];stats=[]
for i in range(1,501):
 d=2*i;q=np.flatnonzero(R[:-d]&R[d:]);q=q[(q>=A//2)&(2*(q+d)<=3*B)]
 low=np.maximum((q+d+2)//3,2*A-q-d);high=np.minimum(3*q-d,2*B-q-d)
 def count(ok):
  p=np.flatnonzero(ok)
  return int(np.maximum(0,np.searchsorted(p,high,'right')-np.searchsorted(p,low)).sum())
 actual=count(L[:-d]&L[d:])
 caps=[count(L[:-d]&s[d:]) for s in masks]
 # Purity prevents distance 12 on the left and distance 6 on the right.
 if d in (6,12):caps=[0]*4
 if d==18:
  improved=[]
  for z in levels:
   s=x>=2
   for r in np.flatnonzero(P[:z+1]):s&=(x%r!=0)|(x==r)
   improved.append(count(L[:-d]&np.roll(P,6)[:-d]&s[d:]&np.roll(s,-6)[d:]))
  assert all(actual<=c<=old for c,old in zip(improved,caps))
  print('d18 outward',improved)
 assert all(x>=y for x,y in zip(caps,caps[1:]+[actual]))
 stats.append([d,*caps,actual])
 log.append([250+i,f'Diferença d={d}',f'Colisões não ordenadas: {actual}. Cotas progressivas: '+', '.join(map(str,caps))+'.','Mesma faixa n=10.001–14.096. Cortes em 5, 13, 31 e 61.'])
for name,head,rows,sep in [('shifts.csv',['d','cap5','cap13','cap31','cap61','exact'],stats,','),('experiments.tsv',['Rodada','Meta','Resultado','Evidência'],log,'\t')]:
 with (D/name).open('w') as f:
  w=csv.writer(f,delimiter=sep);w.writerow(head);w.writerows(rows)
# independent target enumeration and histogram of the distances
from collections import Counter
c=Counter();total=0
qr=np.flatnonzero(R)
for n in range(A,B+1):
 v=qr[(2*qr>=n)&(2*qr<=3*n)];v=v[L[2*n-v]]
 total+=len(v)*(len(v)-1)//2
 for j,q in enumerate(v):
  c.update(map(int,v[j+1:np.searchsorted(v,q+1000,'right')]-q))
assert all(c[s[0]]==s[-1] for s in stats)
print('sums',np.sum(stats,axis=0).tolist(),'all distances',total)
# Full-range cap: count earlier genuine left endpoints for each later screened
# endpoint. Direct target-wise scan used only for this total and the audit.
allcaps=[0]*len(levels);filtered=[0]*len(levels)
for n in range(A,B+1):
 v=qr[(2*qr>=n)&(2*qr<=3*n)]
 pp=(2*n-v)[::-1];exact=L[pp].astype(int)
 before=np.cumsum(exact)-exact;after=exact.sum()-np.cumsum(exact)
 for j,s in enumerate(masks):
  hi=int(before@s[pp]);lo=int(after@s[pp])
  allcaps[j]+=hi;filtered[j]+=min(hi,lo)
print('all forward and best per target',allcaps,filtered)
(D/'totals.json').write_text(json.dumps(dict(exact_all=total,short_exact=sum(c.values()),all_forward=allcaps,all_best=filtered,outward18=improved)))
