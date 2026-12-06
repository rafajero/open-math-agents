"""30 blocks, three successive tests per block. All endpoints and counts are exact."""
import csv,json
from pathlib import Path
from fractions import Fraction
import numpy as np
from math import isqrt
D=Path(__file__).parent
starts=[301,557,813,1069,1325,1581,1837,2093,2349,2605,3101,4001,5001,6501,8001,10001,13001,16001,20001,25001,32001,40001,50001,65001,80001,100001,130001,160001,220001,300001]
N=2*(max(starts)+256)+50
p=np.ones(N,dtype=bool);p[:2]=False
for r in range(2,isqrt(N)+1):
 if p[r]:p[r*r::r]=False
def endpoints(d):
 z=np.zeros_like(p);z[:-d]|=p[d:];z[d:]|=p[:-d];return z&p
e6,e12=endpoints(6),endpoints(12)
six=e6&~e12;twelve=np.flatnonzero(e12&~e6)
anchors=np.flatnonzero(p[:-6]&p[6:])[:8]
def bound(vals):
 if not vals:return 0
 s=sum(vals);f=sum(v*(v-1) for v in vals)
 if not s:return len(vals)
 a=max(1,(f+s-1)//s)
 def b(a):return Fraction(len(vals)*a*(a+1)-2*a*s+f,a*(a+1))
 assert b(a)<=b(a+1) and (a==1 or b(a)<=b(a-1))
 return b(a).__floor__()
def prime(x):return x>=2 and all(x%d for d in range(2,isqrt(x)+1))
def only(x,g,h):return prime(x) and any(prime(x+d) for d in (-g,g)) and not any(prime(x+d) for d in (-h,h))
def homogeneous(n):
 for a in range(2,n-5):
  if all(p[z] for z in (a,a+6,2*n-a,2*n-a-6)):return a
 return 0
log=[];results=[];certs=[]
for j,start in enumerate(starts):
 block=[]
 for n in range(start,start+256):
  lo=(n+1)//2;hi=3*n//2;q=twelve[np.searchsorted(twelve,lo):np.searchsorted(twelve,hi,side='right')]
  q=q[six[2*n-q]]
  l=int(sum(q<n));u=int(sum(q>=n))
  if n==start:
   direct=[v for v in range(lo,hi+1) if only(v,12,6) and only(2*n-v,6,12)]
   assert direct==list(q)
  proxy=not any(p[2*n-anchors]&p[2*n-anchors-6])
  block.append((n,l,u,proxy))
  if l+u==0:
   a=homogeneous(n);certs.append((n,a))
  results.append((n,l,u,int(proxy)))
 def record(k,goal,out,ev):
  log.append([71+3*j+k,goal,out,ev])
 nrange=f'n={start}–{start+255}'
 old=sum(u>0 for _,l,u,h in block);resc=sum(u==0 and l>0 for _,l,u,h in block)
 zeros=sum(l+u==0 for _,l,u,h in block)
 record(0,'Testar parcela pura-12 maior · '+nrange,f'{old}/256 alvos com q≥n; mínimo de representações nessa ordem: {min(u for _,l,u,h in block)}.','Enumeração no intervalo proporcional.')
 record(1,'Inverter a ordem · '+nrange,f'{resc} resgates adicionais com q<n. Após a união ficaram {zeros} alvos sem par misto interior.','Os tipos puros são disjuntos; não há duplicidade na diagonal.')
 filtered=[r for r in block if r[3]]
 raw=bound([l+u for _,l,u,_ in filtered])
 strat=sum(bound([l+u for n,l,u,_ in filtered if n%15==c]) for c in range(15))
 z=sum(l+u==0 for _,l,u,_ in filtered)
 assert min(raw,strat)>=z
 record(2,'Avaliar a cota pelos momentos · '+nrange,f'{len(filtered)} alvos após retirar os centros das oito bases. Zeros reais: {z}. Cotas superiores global e por classes: {raw} e {strat}.','Momentos fatoriais inteiros; arredondamento por classe módulo 15.')
for name,head,rows,delim in [('experiments.tsv',['Rodada','Meta','Resultado','Evidência'],log,'\t'),('counts.csv',['n','lower12','upper12','proxy'],results,','),('fallback.csv',['n','lower_gap6_start'],certs,',')]:
 with (D/name).open('w') as f:
  w=csv.writer(f,delimiter=delim);w.writerow(head);w.writerows(rows)
print('totals',len(results),sum(u>0 for _,l,u,h in results),sum(l>0 and not u for _,l,u,h in results),len(certs),'bad fallback',sum(a==0 for _,a in certs),'last zero',certs[-1])
