"""Regression of arithmetic cases. Does not simulate an embedding or a host."""
import csv, itertools, sys, collections
from pathlib import Path
here=Path(__file__).resolve().parent
rows=[]
def add(r,a,t,p,q,group):
 c=r+1+a
 key=f'{r},{c},{t},{p},{q}'
 assert 3<=r<c and 0<=q<=p
 # Normalize when the original source is unrequested, preserving k.
 k=c+1+p+t
 if not q and a>=2:
  c-=1;p+=1;a-=1
 assert k==c+1+p+t and a==c-1-r
 h=max(0,(r-1)//2-p)
 cut=r+2*t+3
 lo=2*h+2*t
 assert lo<=cut
 if r==3 or a<2:route='Chord'
 elif t==0:route='ArmFree'
 elif a<=cut:
  route='Fresh'
  assert (2*(p+t)+r-a+1)//2>=p-1
  assert (2*(p+t)+(c-1)-a+1)//2>=p+t
 else:
  route='Retry'
  assert a>=lo and c>r+t+h
  assert t+h+t//2<=a
 rows.append(dict(perfil=key,grupo=group,via=route,ordem=k,curta=cut,longa=lo,sobreposicao=int(lo<=a<=cut)))
old={w['perfil'] for w in csv.DictReader((here/'sample_BM.csv').open()) if w['grupo']=='BC'}
assert len(old)==14
for b,t in itertools.product(range(3,426),range(19,25)):
 r=2*b+1;c=r+b+t+4
 add(r,c-r-1,t,2,1,'BC' if f'{r},{c},{t},2,1' in old else 'grade')
assert len(rows)==2538 and {z['perfil'] for z in rows if z['grupo']=='BC'}==old
for r,t,(p,q),delta in itertools.product((3,4,7,14,37,318,822,5001),(0,1,7,20,501),((2,0),(1,1),(5,1),(9,2)),(-2,-1,0,1,2,3,79)):
 add(r,r+2*t+3+delta,t,p,q,'limit' if not q else 'extension')
assert len(rows)==len({z['perfil'] for z in rows})==3658
print(collections.Counter(r['grupo'] for r in rows),collections.Counter(r['via'] for r in rows))
if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
else:
 assert list(csv.DictReader((here/'sample_BN.csv').open()))==[{k:str(v) for k,v in x.items()} for x in rows]
