"""One test for each n=301..10300. No assumption of residual membership."""
from pathlib import Path
from math import isqrt
import numpy as np
import csv
D=Path(__file__).parent
P=np.arange(21000)>=2
for r in range(2,isqrt(len(P))+1):
 if P[r]:P[r*r::r]=False
def near(g):return np.roll(P,g)|np.roll(P,-g)
h6,h12=near(6),near(12)
anchors=np.flatnonzero(P[:-6]&P[6:])[:8]
right=np.flatnonzero(P&h12)
rows=[];blocks=[];witnesses=[]
def budget(m):
 N=len(m);S=sum(m);F=sum(x*(x-1) for x in m)
 a=max(1,(F+S-1)//S) if S else 1
 return N,S,F,a, N*a*(a+1)-2*a*S+F
for start in range(301,10301,100):
 group=[]
 for n in range(start,start+100):
  T=2*n;q=right[(2*right>=n)&(2*right<=3*n)];p=T-q
  hits=P[p]; live=~h6[p]; slots=set(map(int,q[live]))
  # Maximum matching of the surviving paths with edges of length twelve.
  matched=0
  for b in sorted(slots):
   if b in slots and b+12 in slots:
    slots.remove(b);slots.remove(b+12);matched+=1
  cap=int(live.sum())-matched;K=int(hits.sum())
  mixed=hits&h6[p];hom=any(int(x)+12 in sethits for sethits in [set(map(int,q[hits]))] for x in sethits)
  assert K<=cap or mixed.any() or hom
  fallback=bool((P[T-anchors]&P[T-anchors-6]).any())
  M=int((mixed&~h12[p]&~h6[q]).sum())
  row=[22751+n-301,n,start,int(fallback),K,cap,matched,int(mixed.sum()),M];rows.append(row)
  if not fallback and K<=cap:group.append(row)
 m=[r[-1] for r in group];N,S,F,a,cost=budget(m);den=a*(a+1)
 if not N:branch='vazio';cert=0
 elif cost<den:
  branch='P04'
  # Round individual M down/up to even for independent interval envelopes.
  low=sum(x//2*2 for x in m);upper=sum((x+x%2)*(x+x%2-1) for x in m)
  cert=int(N*den-2*a*low+upper<den)
 else:
  branch='P05';cert=0
  for row in group:
   n=row[1];v=np.arange(2,n-5)
   if row[-1]:
    t=right[(2*right>=n)&(2*right<=3*n)]
    t=t[~h6[t]&P[2*n-t]&h6[2*n-t]&~h12[2*n-t]]
    assert len(t)==row[-1]
    witnesses.append((n,0,int(t[0])))
   else:
    for g in (6,12):
     k=v[(v+g<=n)&P[v]&P[v+g]&P[2*n-v]&P[2*n-v-g]]
     if len(k):
      witnesses.append((n,g,int(k[0])));break
    else:raise ValueError(n)
   cert+=1
 blocks.append([start,N,S,F,a,cost,branch,cert])
for file,header,data in [('tests','rodada n bloco filtro K teto matching mistos M',rows),('blocks','bloco N S F a custo ramo certificado',blocks),('witnesses','n distancia ancora',witnesses)]:
 with (D/(file+'.csv')).open('w') as f:
  w=csv.writer(f);w.writerow(header.split());w.writerows(data)
from collections import Counter
print(Counter(r[-2] for r in blocks),sum(r[-1] for r in blocks if r[-2]=='P04'),sum(r[4]>r[5] for r in rows),sum(r[4]>r[5] and not r[3] for r in rows),sum(r[1] for r in blocks))
