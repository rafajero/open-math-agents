"""Arithmetic audit of Detour. Run check_BA.py first for the input table.
The 17,033 input profiles all have at least one request at the source.
The extra family is outside Cross.Scope by Cross.remaining.
No enumeration of host digraphs. No estimates of asymptotic coverage.
"""
import csv,sys,json,collections,hashlib
from pathlib import Path
here=Path(__file__).resolve().parent
old=here/'sample_BA.csv'
if not old.exists():old=here.parent/'BA/sample_BA.csv'
assert hashlib.sha256(old.read_bytes()).hexdigest()=='cdebc59421eb3d373f6193b6f7ca0884fac0f45105b705ddd5e6f489c8db0cd9'
rows=[]
seen=set()
def check(signature,t,previous,group):
 r,a,v=json.loads(signature)
 assert 3<=r and t>0
 c=r+a+1
 p=len(v)-t
 assert v.count(c)==t and c-1 in v
 h=max(0,(r-1)//2-p)
 sites=set(v)-{c-1,c}
 i=next(iter(sites),0)
 ok=len(sites)<=1 and (i<r or 2*(c-1-i)<=r+2*t+4 or
   (4*(i+h+1)+5*t<=4*c and c-1-i<=8*(t-p+3)))
 if len(sites)<=1 and t<=4*p+12 and c-1-i<=8*(t-p+3):
  assert ok or previous
 if signature in seen:
  assert group=='boundary' and previous==False
  return
 seen.add(signature)
 via='anterior' if previous else 'Detour' if ok else 'fora'
 rows.append(dict(perfil=signature,grupo=group,t=t,h=h,anterior=int(previous),One=int(ok),via=via))
with old.open() as f:
 for x in csv.DictReader(f):check(x['perfil'],int(x['t']),x['via']!='fora','BA')
assert len(rows)==17033
assert collections.Counter(x['via'] for x in rows)=={'anterior':16583,'Detour':64,'fora':386}
for b in range(23,161):
 r=2*b+1;a=b+19;c=r+a+1
 sig=json.dumps([r,a,[r,c-1]+[c]*16],separators=(',',':'))
 check(sig,16,False,'boundary')
 assert next(x['via'] for x in rows if x['perfil']==sig)==('Detour' if b<=117 else 'fora')
# At N=2R, s=6R+1 both width estimates allow exactly 3N starts.
# This does not construct a graph.
for R in range(1,66):
 N=2*R;s=6*R+1
 assert s-1==N+R+s//2==3*N and N+s==8*R+1
for group in ('BA','boundary'):
 print(group,collections.Counter(x['via'] for x in rows if x['grupo']==group))
print('BB',len(rows),collections.Counter(x['via'] for x in rows))
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
else:
 with (here/'sample_BB.csv').open() as f:
  assert list(csv.DictReader(f))==[{k:str(v) for k,v in x.items()} for x in rows]

