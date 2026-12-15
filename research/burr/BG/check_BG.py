from pathlib import Path
import sys,csv,collections
here=Path(__file__).resolve().parent
rows=[]
for g in range(6,18):
 for t in range(3*g+1,3*g+7):
  z=14*t+16*g+25
  for b in (range(3,426) if g==6 else range(z-2,z+5)):
   miss=[]
   for s in range(2*t+3,b+t-2):
    N=b+t+g-3-s;W=t+3+s//2
    if W+N+2*t+g+1<=s and 3*N>=W+N-1+4*g-t:miss.append(s)
   assert bool(miss)==(b==z or b>=z+3)
   if miss:assert (2*b+8*t+4*g+3)//3 in miss
   old=g==6 and (b==14*t+96 or b>=14*t+99)
   rows.append(dict(perfil=f'G{g}-t{t}-b{b}',grupo='extension' if g>6 else 'limit' if old else 'BC',via='fora' if miss else 'amostra' if g>6 else 'novo' if old else 'anterior'))
print(collections.Counter((z['grupo'],z['via']) for z in rows))
assert len(set(r['perfil'] for r in rows))==len(rows)==3000
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
else:
 assert list(csv.DictReader((here/'sample_BG.csv').open()))==[{k:str(v) for k,v in x.items()} for x in rows]

