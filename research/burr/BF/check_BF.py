"""Check the BF frontier against BE. Only fixed numeric tests, not host enumeration."""
from pathlib import Path
import sys,csv,json,collections
here=Path(__file__).resolve().parent
rows=[]
for t in range(19,25):
 for b in range(3,426):
  r=2*b+1;a=b+t+3;c=r+a+1
  miss=[]
  for s in range(2*t+3,b+t-2):
   N=a-s;W=t+3+s//2
   if W+N+2*t+2<=s and 3*N>=W+N-1+24-t:miss.append(s)
  assert bool(miss)==(b==14*t+96 or b>=14*t+99)
  if miss:assert (2*b+8*t+17)//3 in miss
  old=b==14*t+86 or b>=14*t+89
  assert not miss or old
  rows.append(dict(perfil=json.dumps([r,a,[r,c-1]+[c]*t],separators=(',',':')),t=t,grupo='limit' if miss else 'extension' if old else 'BC',via='fora' if miss else 'novo' if old else 'anterior'))
print(collections.Counter(z['via'] for z in rows))
assert len(rows)==len(set(z['perfil'] for z in rows))==2538
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
else:
 assert list(csv.DictReader((here/'sample_BF.csv').open()))==[{k:str(v) for k,v in x.items()} for x in rows]

