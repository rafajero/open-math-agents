"""Fixed-presentation arithmetic. Negative results apply only to BridgeRank.Range."""
from pathlib import Path
import csv,json,sys,hashlib,collections
here=Path(__file__).resolve().parent
src=here/'sample_BD.csv'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='667dc4f87866dc926320e4a383ef21056c0b8228d616baa2a2e9fef581260a44'
rows=[]
def add(sig,t,kind,how):
 rows.append(dict(perfil=sig,t=t,grupo=kind,anterior=int(how=='anterior'),via=how))
old=set()
for row in csv.DictReader(src.open()):
 if row['via']=='fora':old.add(row['perfil'])
 else:add(row['perfil'],int(row['t']),'BC','anterior')
assert len(old)==78 and len(rows)==17395
def key(r,a,V):return json.dumps([r,a,V],separators=(',',':'))
for t in range(19,25):
 for b in range(3,426):
  a=b+t+3;r=2*b+1;c=r+a+1
  sig=key(r,a,[r,c-1]+[c]*t)
  miss=[]
  for s in range(2*t+3,b+t-2):
   N=a-s;W=t+3+s//2
   if W+N+2*t<=s and 3*N>=W+N-1+24-t:miss.append(s)
  assert bool(miss)==(b==14*t+86 or b>=14*t+89)
  if miss:assert (2*b+8*t+13)//3 in miss
  if sig in old:
   assert miss
   old.remove(sig)
  add(sig,t,'limit','fora' if miss else 'Range')
assert not old
for k in range(60):
 for src_flag in [0,1]:
  r=4+k;a=60+k;c=r+a+1;i=r+k//8
  V=[i]*(1+k%3)+list(range(c-3-(i-r),c-1))+[c-1]*src_flag
  assert len(set(V)-{c-1})>=3
  assert all((j==i or (j>i and i+j+3>=r+c)) for j in V if j<c-1)
  p=len(V);M=p-V.count(i)
  t=3*p+9+3*M+(0 if src_flag else 6)
  assert t>3*p+12 and t+3*V.count(i)==6*p+9+(0 if src_flag else 6)
  add(key(r,a,V+[c]*t),t,'extension','countFit' if src_flag else 'bonus')
assert len(rows)==len(set(v['perfil'] for v in rows))==20053
print(collections.Counter((z['grupo'],z['via']) for z in rows))
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
else:
 assert list(csv.DictReader((here/'sample_BE.csv').open()))==[{k:str(v) for k,v in x.items()} for x in rows]

