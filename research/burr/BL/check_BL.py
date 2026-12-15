"""Exact checks on shifts. No hosts sampled. via=fora means outside BK."""
import csv,sys
from pathlib import Path
here=Path(__file__).resolve().parent
rows=[]
def check(g,t,b,u,tag):
 r=2*b+u;c=r+b+t+g-2
 possible=[]
 for s in range(t,b+t-2):
  n=c-1-r-s;Y=n+t+3+(s+1)//2
  missed=s-(Y+2*(t+1)+3+g)
  surplus=3*n-(Y-1+4*g-t)
  if missed>=0 and surplus>=0:possible.append((s,n,Y,missed,surplus))
 assert possible
 edge=b==14*t+16*g+49
 if edge:
  assert possible==[(12*t+12*g+36,3*t+5*g+10,10*t+11*g+31,0,0)]
  s,n,Y,missed,surplus=possible[0]
  assert 4*(g+1)-t<=n and 3*n<Y-1+4*(g+1)-t
  assert s-g-(2*(t+1)+4)==Y-1
 rows.append(dict(perfil=f'{r},{c},{t},2,1',grupo=tag,via='fora',opcoes=len(possible),deslocamentos=' '.join(str(a[0]) for a in possible),bloco=10*t+11*g+30 if edge else 0))
for v in csv.DictReader((here/'sample_BK.csv').open()):
 if v['grupo']=='BC' and v['via']=='fora':
  r,c,t,p,q=map(int,v['perfil'].split(','))
  check(6,t,r//2,1,'BC')
assert len(rows)==14
for g in range(6,21):
 for t in range(3*g+1,3*g+4):
  for u in (0,1):
   if (g,t,u) not in [(6,19,1),(6,20,1)]:check(g,t,14*t+16*g+49,u,'extension')
assert len(rows)==len(set(a['perfil'] for a in rows))==102
assert sum(a['bloco']>0 for a in rows)==90
Y=set(range(44,330))
E=set(range(135,141))|set(range(232,238))|set(range(329,335))
assert len(Y)==286 and len(E)==18 and all(len(E.intersection(range(j,j+97)))>=6 for j in Y)
print('102 profiles. 90 tight. 14 BK residuals preserved. Abstract cover verified.')
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
else:assert list(csv.DictReader((here/'sample_BL.csv').open()))==[{k:str(v) for k,v in x.items()} for x in rows]
