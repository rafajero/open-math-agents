"""Arithmetic checks on the fixed presentation. No host enumeration."""
from pathlib import Path
import csv,json,sys,hashlib,collections
here=Path(__file__).resolve().parent
src=here/'sample_BC.csv'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='43de55f966f39a30cc53d975ee35f061fe8f6535b6b83a8f163d225d8450b340'
rows=[]
def add(sig,t,kind,prior):
 r,a,V=json.loads(sig);c=r+a+1;p=len(V)-t
 assert V.count(c)==t and c-1 in V and r>=3
 S=set(V)-{c,c-1}
 i=next(iter(S),0)
 f=len(S)<=1 and (i<r or 2*(c-1-i)<=r+2*t+4 or 3*(i+max(0,r//2-p))+4*t<=3*c)
 if not prior:
  assert r%2==1 and V[:2]==[r,c-1] and p==2
  assert f==(t<=18)
 rows.append(dict(perfil=sig,t=t,grupo=kind,anterior=int(prior),via='anterior' if prior else 'DualRank' if f else 'fora'))
for row in csv.DictReader(src.open()):
 if row['grupo']!='window':add(row['perfil'],int(row['t']),'BC',row['via']!='fora')
assert len(rows)==17315
for t in (16,19,20,21):
 for b in (range(321,401) if t==16 else range(400,426)):
  r=2*b+1;a=b+t+3;c=r+a+1
  add(json.dumps([r,a,[r,c-1]+[c]*t],separators=(',',':')),t,'extension' if t==16 else 'limit',False)
assert len(rows)==len(set(v['perfil'] for v in rows))==17473
tot=collections.Counter((z['grupo'],z['via']) for z in rows)
print(tot)
assert tot=={('BC','anterior'):17294,('BC','DualRank'):21,('extension','DualRank'):80,('limit','fora'):78}
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
else:
 assert list(csv.DictReader((here/'sample_BD.csv').open()))==[{k:str(v) for k,v in x.items()} for x in rows]
