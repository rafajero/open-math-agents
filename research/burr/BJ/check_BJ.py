"""Direct numerical check of both exits, for occupied and cropped sources."""
import csv,sys,collections
from pathlib import Path
here=Path(__file__).resolve().parent
rows=[]
def check(g,t,p,q,b,parity,group):
 r=2*b+parity;c=r+b+t+g-p
 sig=f'{r},{c},{t},{p},{q}'
 if q==0:
  q=1;p+=1;c-=1
 z=(t-3*g+2)//3
 assert p+2*z<=t and b>=p+z+1
 assert c+p==r+b+t+g and 1<=q<p<=t-2 and b>=p+3 and 3*g+1<=t<=4*g
 B=14*t+16*g+3*p+6*q+33-5*z
 miss=[]
 for s in range(2*t+3,t+b-p):
  N=c-1-r-s;W=t+q+2+s//2;e=p-q-1
  if s+e>=N+W+2*t+g+3-z+2*(p-q) and 3*N>=W+N-1-e+4*g-t:miss.append(s)
 assert bool(miss)==(b==B or b>=B+3)
 if miss:assert 12*t+12*g+4*q+25+2*p-4*z+(2*(b-B)+2)//3 in miss
 how='faixa' if not miss else 'B155' if t<=3*p+9+3*q else 'fora'
 rows.append(dict(perfil=sig,grupo=group,via=how,teste=int(not miss)))
prior=list(csv.DictReader((here/'sample_BI.csv').open()))
for row in prior:
 if row['grupo']=='BC' and row['via']=='fora':
  r,c,t,p,q=map(int,row['perfil'].split(','))
  assert t<=21
  check(6,t,p,q,r//2,1,'BC')
assert len(rows)==54
for g in (8,14):
 for t in (3*g+1,3*g+4,4*g):
  z=(t-3*g+2)//3
  for p,q in [(1,0),(4,0),(3,1),(3,2),(5,2),(t-2*z,t-2*z-1)]:
   B=14*t+16*g+3*p+6*q+33-5*z+(9 if q==0 else 0)
   for b in range(B-2,B+5):
    for parity in (0,1):check(g,t,p,q,b,parity,'extension' if q else 'limit')
print(collections.Counter((z['grupo'],z['via']) for z in rows))
assert len(rows)==len(set(z['perfil'] for z in rows))==558
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
else:
 assert list(csv.DictReader((here/'sample_BJ.csv').open()))==[{k:str(v) for k,v in x.items()} for x in rows]
