"""Replay numerical AZ tests, then check Cross.Focus and Cross.Fans.
Place check_{AY,AZ}.py beside this file or in the sibling AY and AZ directories.
No graph search. With a filename, write the results. Otherwise compare to the CSV.
"""
from pathlib import Path
import runpy,sys,csv,collections,json,tempfile
root=Path(__file__).resolve().parent
old=root/'check_AZ.py'
if not old.exists():old=root.parent/'AZ/check_AZ.py'
with tempfile.TemporaryDirectory() as tmp:
 args=sys.argv
 sys.argv=[str(old),str(Path(tmp)/'AZ.csv')]
 az=runpy.run_path(str(old),run_name='__main__')
 sys.argv=args
ay=az['ay']
seen=set()
out=[]
def probe(x,group):
 if x['perfil'] in seen:return
 seen.add(x['perfil'])
 r,a,v=json.loads(x['perfil']);t=x['t'];c=r+a+1;p=v[:-t];h=x['h']
 assert v[-t:]==[c]*t and c-1 in p and h==max(0,(r-1)//2-len(p))
 internal=set(p)-{c-1}
 focus=len(internal)<=1 and all(i<r or 2*(c-1-i)<=r+2*t+4 or 3*(i+h+1)+4*t<=3*c for i in internal)
 if len(internal)<=1 and t<=3*len(p)+9:
  assert focus or 2*a<=r+2*t+4 or r<=2*len(p)+3
 def allows(s,i):
  X=i+s
  if (i<r and X<r+3) or r+s<=i+2*(t+1):return True
  L=(r+s-i-2*t-1)//2
  bottom=max(L,2*L+c-2-X)
  top=min([s,X+1-r]+[j+X+4-r-c for j in internal if X<j])
  if s in (t,t+h):
   brute=any(m<=s and r+m<=X+1 and L<=m and 2*L+max(0,c-1-X)<=m+1 and all(r+c+m<=j+X+4 for j in internal if j>X) for m in range(s+1))
   assert (bottom<=top)==brute
  return X+1<c and 2*(max(r,i)+h+1)+3*t<=2*c and bottom<=top
 fans=all(all(allows(s,i) for i in p) for s in range(t,t+h+1))
 several=t>=2 and a<=4*t+4 and r+t+h<c and all(r<=i<=r+2*t+3 and 2*(i+h+1)+3*t<=2*c for i in internal)
 assert not several or fans
 via='anterior' if x['via']!='fora' else 'Focus' if focus else 'Fans' if fans else 'fora'
 out.append(dict(perfil=x['perfil'],grupo=group,h=h,t=t,antes=x['via'],Focus=int(focus),Fans=int(fans),several=int(several),via=via))
for x in az['rows']:probe(x,'replay')
assert len(out)==15135 and sum(x['via']=='Focus' for x in out)==40 and not any(x['via']=='fora' for x in out)
def add(r,a,p,t,group):
 x=ay['evaluate'](r,a,p+[r+a],t)
 if not x:return
 n=len(az['rows'])
 az['probe'](ay['check'](x,group),group)
 if len(az['rows'])>n:probe(az['rows'][-1],group)
for b in range(18,39):
 r=2*b+1
 for t in [9,10,11,12,15,16,17]:
  for k in [3,4,5]:
   for j in [0,1]:add(r,b+t+k,[r+j],t,'um destino')
  for j in [1,2,4,6]:add(r,b+t+4,[r,r+j],t,'dois destinos')
for m in range(5,32):
 r=8*m+1
 for a in [6*m+4,7*m+4,8*m+4,8*m+5]:
  for k in [2,3,4,5]:
   add(r,a,[r+j%k for j in range(m-1)],2*m,'multiplicidades')
for group in ['replay','um destino','dois destinos','multiplicidades']:
 rows=[x for x in out if x['grupo']==group]
 print('BA',group,len(rows),dict(collections.Counter(x['via'] for x in rows)))
for b in range(18,39):
 if b<23:continue
 r=2*b+1;a=b+19
 assert any(x['via']=='fora' and json.loads(x['perfil'])==[r,a,[r,r+a]+[r+a+1]*16] for x in out)
print('BA',len(out),dict(collections.Counter(x['via'] for x in out)))
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=out[0],lineterminator='\n');w.writeheader();w.writerows(out)
else:
 with (root/'sample_BA.csv').open() as f:assert list(csv.DictReader(f))==[{k:str(v) for k,v in x.items()} for x in out]
