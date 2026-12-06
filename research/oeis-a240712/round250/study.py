"""Thirty blocks; count incidences by prefix sums, bound collisions from marginals,
then select and replay a small actual covering family."""
import csv,json
from pathlib import Path
from bisect import bisect_left
import numpy as np
from math import isqrt
D=Path(__file__).parent
ref=list(csv.DictReader((D.parent/'round160/counts.csv').open()))
starts=[int(ref[i]['n']) for i in range(0,len(ref),256)]
limit=2*(max(starts)+600)+30
P=np.ones(limit,dtype=bool);P[:2]=False
for r in range(2,isqrt(limit)+1):
 if P[r]: P[r*r::r]=False
def typ(d):
 e=np.zeros_like(P);e[:-d]|=P[d:];e[d:]|=P[:-d];return e&P
a,b=typ(6),typ(12);six=a&~b;twelve=np.flatnonzero(b&~a)
pref=np.r_[0,np.cumsum(six[1::2])]
bits=np.packbits(six[1::2],bitorder='little').tobytes()
def mask(q,n):
 l=max(n,(2*q+2)//3);h=min(n+255,2*q)
 if l>h:return 0,0
 i=l-(q+1)//2
 s=int(pref[i+h-l+1]-pref[i])
 j=i//8
 word=int.from_bytes(bits[j:j+(i%8+h-l+8)//8],'little')
 return ((word>>(i%8))&((1<<(h-l+1))-1))<<(l-n),s
def rows(n):
 out={}
 for q0 in twelve[bisect_left(twelve,(n+1)//2):bisect_left(twelve,3*(n+255)//2+1)]:
  q=int(q0);v,s=mask(q,n)
  assert v.bit_count()==s
  if s:out[q]=(v,s)
 return out
log=[];summary=[]
for j,n in enumerate(starts):
 A=rows(n);ds=sorted((s for v,s in A.values()),reverse=True)
 S=sum(ds); cap=2*sum(i*s for i,s in enumerate(ds))
 vs=[int(r['lower12'])+int(r['upper12']) for r in ref[256*j:256*j+256]]
 F=sum(v*(v-1) for v in vs);assert S==sum(vs) and F<=cap
 target=0
 for v,s in A.values():target|=v
 left=target;chosen=[];repeats=0;selected_incidences=0
 while left:
  q=max(A,key=lambda q:(A[q][0]&left).bit_count())
  v,s=A[q];gain=(left&v).bit_count();assert gain>0
  repeats+=s-gain;selected_incidences+=s;chosen.append(q);left &= ~v
 covered=target.bit_count();assert covered==sum(v>0 for v in vs)==selected_incidences-repeats
 lb=0;w=0
 while w<covered:w+=ds[lb];lb+=1
 adjacent=0
 for q in chosen:adjacent|=mask(q,n+256)[0]
 # Verify all positive targets via trial of the stored catalogue against the sieve.
 for k in range(256):
  t=n+k
  ok=any(t<=2*q<=3*t and six[2*t-q] for q in chosen)
  assert ok==(vs[k]>0)
 summary.append(dict(start=n,S=S,F=F,cap=cap,largest=ds[0],covered=covered,selected=chosen,lower=lb,adjacent=adjacent.bit_count(),repeats=repeats))
 def rec(k,goal,result,why):log.append([161+3*j+k,goal+f' · n={n}–{n+255}',result,why])
 rec(0,'Somar incidências por intervalo',f'S={S} com {len(ds)} parcelas q ativas. Conferência com a R160 exata.','Uma diferença de prefixos por q, sem listar as partições.')
 rec(1,'Limitar colisões só com marginais',f'Cota para F={cap}; contagem de referência={F}. Maior linha cobre {ds[0]} de 256.','Ordenar frequências das linhas; cota atingível por suportes abstratos aninhados.')
 rec(2,'Comprimir e transferir o certificado',f'{len(chosen)} parcelas cobrem {covered}/256; mínimo necessário ≥{lb}. No bloco seguinte o mesmo catálogo cobre {adjacent.bit_count()}/256.','Seleção gulosa; repetição contada uma vez por incidência já coberta. Verificação alvo a alvo.')
(D/'results.json').write_text(json.dumps(summary))
with (D/'experiments.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t');w.writerow(['Rodada','Meta','Resultado','Evidência']);w.writerows(log)
print([(k,sum(v[k] for v in summary)) for k in ('S','F','cap','largest','covered','adjacent','repeats')])
print('catalogues',min(len(v['selected']) for v in summary),max(len(v['selected']) for v in summary),sum(len(v['selected']) for v in summary))
