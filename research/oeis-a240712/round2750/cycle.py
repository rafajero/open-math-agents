"""2000 shifts. Partition collision counts before choosing the relaxed orientation."""
import csv,json
from collections import Counter
from pathlib import Path
from math import isqrt,gcd
import numpy as np
D=Path(__file__).parent
A,B=10001,14096;N=2*B+5100
x=np.arange(N);P=x>=2
for r in range(2,isqrt(N)+1):
 if P[r]:P[r*r::r]=False
def ep(a,g):return a&(np.roll(a,g)|np.roll(a,-g))
a,b=ep(P,6),ep(P,12);L=a&~b;R=b&~a
s=x>=2
for r in np.flatnonzero(P[:62]):s&=(x%r!=0)|(x==r)
S=ep(s,6);qr=np.flatnonzero(R);truth=Counter();allc=0
for n in range(A,B+1):
 v=qr[(2*qr>=n)&(2*qr<=3*n)];v=v[L[2*n-v]];allc+=len(v)*(len(v)-1)//2
 for j,q in enumerate(v):truth.update(map(int,v[j+1:]-q))
rows=[];log=[]
for i in range(2000):
 d=1002+2*i;q=np.flatnonzero(R[:-d]&R[d:]);q=q[(2*q>=A)&(2*(q+d)<=3*B)]
 lo=np.maximum((q+d+2)//3,2*A-q-d);hi=np.minimum(3*q-d,2*B-q-d)
 lists=[np.flatnonzero(v) for v in (L[:-d]&S[d:],S[:-d]&L[d:],S[:-d]&S[d:],L[:-d]&L[d:])]
 def hits(ls):return np.maximum(0,np.searchsorted(ls,hi,'right')-np.searchsorted(ls,lo))
 u,v,w,c=map(hits,lists);exact=int(c.sum());assert exact==truth[d]
 left=int(u.sum());either=min(left,int(v.sum()));cell=int(np.minimum(u,v).sum())
 best=np.minimum(u,v);lower=np.maximum(0,u+v-w)
 for m in (3,5,7,15,35):
  ub=np.zeros(len(q),dtype=int);lb=ub.copy()
  for r in range(m):
   U,V,W=[hits(z[z%m==r]) for z in lists[:3]]
   ub+=np.minimum(U,V);lb+=np.maximum(0,U+V-W)
  if m==3 and d%3:assert ub.sum()==cell
  best=np.minimum(best,ub);lower=np.maximum(lower,lb)
 assert np.all(lower<=c) and np.all(c<=best)
 g=gcd(d,105);vals=[d,g,left,either,cell,int(best.sum()),exact,int(lower.sum())];rows.append(vals)
 log.append([751+i,f'Diferença {d} · mdc com 105 = {g}',f'Cota unilateral {left}; orientações por célula {vals[5]}; exato {exact}; cota inferior {vals[7]}.','Cortes em 61. Auditoria independente por alvo.'])
for f,header,data,sep in [('rows.csv',['d','gcd105','forward','global_min','per_q_min','adaptive_upper','exact','adaptive_lower'],rows,','),('experiments.tsv',['Rodada','Meta','Resultado','Evidência'],log,'\t')]:
 with (D/f).open('w') as h:
  z=csv.writer(h,delimiter=sep);z.writerow(header);z.writerows(data)
groups={}
for g in sorted({r[1] for r in rows}):
 a=[r for r in rows if r[1]==g];groups[g]=[len(a),*np.sum(np.array(a)[:,2:],axis=0).tolist()]
out=dict(all_collisions=allc,larger_than_5000=sum(v for d,v in truth.items() if d>5000),groups=groups,totals=np.sum(np.array(rows)[:,2:],axis=0).tolist())
(D/'summary.json').write_text(json.dumps(out));print(out)
