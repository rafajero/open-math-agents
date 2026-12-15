"""Cross-check every admissible displacement against the single threshold."""
import csv,sys,collections
from pathlib import Path
here=Path(__file__).resolve().parent
rows=[]
def check(g,t,p,q,b,parity,group):
 r=2*b+parity;c=r+b+t+g-p
 sig=f'{r},{c},{t},{p},{q}'
 if q==0:
  q=1;p+=1;c-=1
 z=(t-3*g+2)//3;M=(t+g-1)//g
 assert g>=6 and 1<=q<p and 1<=z<=g and t<=3*(g+z)
 assert p+2*z<=t and b>=p+z+1 and t<=M*g<=t+g
 S=(2*b+8*t+4*g+14-2*z)//3
 first=None
 for s in range(t,t+b-p):
  N=c-1-r-s;W=t+q+2+(s+1)//2
  jump=N+W+2*(t+p-q)+3+g+1-z>s+p-q-1
  assert jump==(s<S)
  if not jump and (M-1)*N>=N+W-(p-q)+M*g-t and first is None:first=s
 N=max(0,c-1-r-S);W=t+q+2+(S+1)//2
 ok=(t+b<S+p+1 or (M-1)*N<N+W-(p-q)+M*g-t)
 assert ok==(first is None)
 if not ok:assert first==S
 if M==4:
  B=14*t+16*g+3*p+6*q+42-5*z
  assert ok==(b<B or b in (B+1,B+2))
 rows.append(dict(perfil=sig,grupo=group,via='teste' if ok else 'fora',M=M,S=S))
for v in csv.DictReader((here/'sample_BJ.csv').open()):
 if v['grupo']=='BC' and v['via']=='fora':
  r,c,t,p,q=map(int,v['perfil'].split(','))
  check(6,t,p,q,r//2,1,'BC')
assert len(rows)==30
for g in (7,11):
 for t in (3*g+1,4*g,4*g+1,5*g,5*g+1,6*g):
  z=(t-3*g+2)//3;M=(t+g-1)//g
  for p,q in [(1,0),(2,1),(3,2),(5,2)]:
   pp,qq=(p,q) if q else (p+1,1)
   def test(b):
    S=(2*b+8*t+4*g+14-2*z)//3
    N=b+t+g-pp-1-S;W=t+qq+2+(S+1)//2
    return t+b<S+pp+1 or (M-1)*N<N+W-(pp-qq)+M*g-t
   edge=next(b for b in range(pp+z+1,5000) if not test(b))
   for b in range(edge-2,edge+5):
    for parity in (0,1):check(g,t,p,q,b,parity,'extension' if q else 'limit')
print(collections.Counter((z['grupo'],z['M'],z['via']) for z in rows))
assert len(rows)==len(set(z['perfil'] for z in rows))==702
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
else:
 assert list(csv.DictReader((here/'sample_BK.csv').open()))==[{k:str(v) for k,v in x.items()} for x in rows]
