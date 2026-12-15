"""Replay the AY sample and probe the new boundaries. Integer profiles only.
Usage: put check_AY.py beside this file (or in ../AY), then python3 check_AZ.py out.csv
"""
from pathlib import Path
import runpy,sys,csv,collections,json,tempfile
dir_=Path(__file__).resolve().parent
old=dir_/'check_AY.py'
if not old.exists():old=dir_.parent/'AY/check_AY.py'
with tempfile.TemporaryDirectory() as t:
 args=sys.argv
 sys.argv=[str(old),str(Path(t)/'replayed.csv')]
 ay=runpy.run_path(str(old),run_name='__main__')
 sys.argv=args
seen=set()
rows=[]
def probe(x,group):
 r,a,v=json.loads(x['perfil']);t=x['t'];c=r+a+1;p=v[:-t];h=x['h']
 if x['perfil'] in seen:return
 seen.add(x['perfil'])
 assert h==max(0,(r-1)//2-len(p)) and len(p)+t==x['d']
 def loss(i):
  if i==c:return 1
  if i<r:return max(0,max(0,i-1)+4-r)//2
  return max(0,r+2*a-2*i-1)//2
 costs=sorted(map(loss,v))
 sort=all(b<=j for j,b in enumerate(costs))
 near=all(2*(c-1-i)<=r+2*t+4 for i in p if i>=r)
 lane=h<=3 or (a>=2*t+2*h-3 and all(r+2*h<=i+t+5 or i+2*t+2*h-3<=r+a for i in p))
 long=h<=3 or a>=max(2*t+2*h-3,t+4*h-9)
 assert not long or lane
 assert not near or sort # source occupied in this sample
 assert not x['Sorted'] or sort
 if r%2==1 and a==r//2+t+3 and r not in p:assert near
 if r%2==1 and a==r+5 and t==1 and len(p)==3 and all(i<=r+7 or i==c-1 for i in p):assert lane
 if r%2==1 and r>=27 and a==r//2+9 and t==6 and len(p)==2 and r in p:
  assert not (near or sort or lane or x['atual']!='fora')
 via='anterior' if x['atual']!='fora' else 'Near' if near else 'Sorted' if sort else 'Long' if long else 'Lane' if lane else 'fora'
 rows.append(dict(perfil=x['perfil'],grupo=group,h=h,t=t,antes=x['atual'],Near=int(near),Sorted=int(sort),Lane=int(lane),Long=int(long),via=via))
for x in ay['rows']:probe(x,'replay')
assert len(rows)==14191 and not any(x['via']=='fora' for x in rows)
assert sum(x['antes']=='fora' for x in rows)==24
for b in range(13,33):
 r=2*b+1
 for t in (1,6):
  for j in (0,1,2,7):
   h=b-2
   bound=max(2*t+2*h-3,t+4*h-9)
   for a in sorted({b+t+2,b+t+3,b+t+4,bound-1,bound,bound+1}):
    x=ay['evaluate'](r,a,[r+j,r+a],t)
    if x:probe(ay['check'](x,'AZ'),'fronteiras')
for group in ['replay','fronteiras']:
 rs=[x for x in rows if x['grupo']==group]
 print(group,len(rs),dict(collections.Counter(x['via'] for x in rs)),sum(x['antes']=='fora' for x in rs))
print(len(rows))
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
else:
 with (dir_/'sample_AZ.csv').open() as f:assert list(csv.DictReader(f))==[{k:str(v) for k,v in x.items()} for x in rows]
