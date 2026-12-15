"""Check sufficient numerical conditions given the extra neighborhood restriction."""
from pathlib import Path
import sys,csv,collections
here=Path(__file__).resolve().parent
rows=[]
def check(r,c,t,p,q,L,grp):
 key=f'{r},{c},{t},{p},{q}'
 b=r//2;G=c+p-r-b-t
 if q==0:
  p,q,c=p+1,1,c-1
 assert G==c+p-r-b-t and G>=1 and b>=p+1 and 1<=q<p and p-q<=t+q and r>=3
 M={6:4,4:5,3:7,2:None}[L]
 assert M is None or t<=M*G
 tested=0
 for s in range(t,b+t-p):
  N=c-1-r-s
  assert N>=G
  Y=N+t+q+2+(s+1)//2-(p-q)
  assert Y>=N+(s+1)//2+2
  if Y+s//L<=s:
   assert M is not None and (M-1)*(N-N//L)<Y
   tested+=1
 rows.append(dict(perfil=key,grupo=grp,via=f'condicional NoFan {L}',G=G,L=L,intervalos=tested))
for v in csv.DictReader((here/'sample_BL.csv').open()):
 if v['grupo']=='BC':
  r,c,t,p,q=map(int,v['perfil'].split(','))
  check(r,c,t,p,q,6,'BC')
  if int(v['bloco']):
   T=int(v['bloco'])+1;s=int(v['deslocamentos'])
   H=2*r-1+s
   assert 2*T+H-1==2*(c+t+2)-2 and H%2==1
assert len(rows)==14
for G in (1,6,10):
 for L,mult in [(6,4),(4,5),(3,7),(2,13)]:
  t=G*mult
  for p,q in [(2,1),(5,2),(3,0)]:
   for b in (8,48,511,4096):
    for par in (0,1):
     r=2*b+par
     check(r,r+b+t+G-p,t,p,q,L,'extension' if q else 'limit')
assert len(rows)==len(set(x['perfil'] for x in rows))==302
print(collections.Counter((r['L'],r['grupo']) for r in rows),sum(r['intervalos'] for r in rows))
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
else:assert list(csv.DictReader((here/'sample_BM.csv').open()))==[{k:str(v) for k,v in x.items()} for x in rows]
