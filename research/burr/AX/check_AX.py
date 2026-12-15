"""Exact integer tests on normalized F4 profiles. No host graphs are sampled."""
import csv,sys,collections,json
from pathlib import Path
def evaluate(r,a,p,t):
 c=r+a+1;d=len(p)+t;v=sorted(p+[c]*t)
 assert min(v)>=0 and r>=4 and a>=2 and c-1 in p and t>0 and max(p)<c
 def price(i):return 1 if i<r else (max(0,c-i-2) if i==r else c-i)//2
 def loss(i):
  if i==c:return 1
  if i<r:return max(0,max(0,i-1)+4-r)//2
  return max(0,r+2*a+2*(i!=r)-2*i-1)//2
 prices=sorted(map(price,p))
 n=next((j for j,b in enumerate(prices) if b>j),len(p))
 q=len(set(i for i in p if price(i)>n))
 assert q>0
 costs=list(map(loss,v))
 book=all(h<=sum(g<h for g in costs) for h in costs)
 room=t+(r-1)//2<=d
 h=max(0,(r-1)//2-len(p))
 new1=r<=2*len(p)+3
 new2=2*a<=r+2*t+4
 new3=all(r+h<=i+t+2 for i in p)
 if new2:assert book
 if room:assert new1
 other=[i for i in p if i<c-1]
 cluster=all(r<=i and all(j<=i+t and j+t<=i+len(p)+2 for j in other) for i in other)
 bridge=all(r+h<=i+t+2 or (r<=i and i+2*t+h<c and all(r<=j and (j<=i+t or r+c<=i+j+2*t+3) for j in other)) for i in other)
 assert not cluster or new1 or bridge or book
 via='AU.Sorted' if book else 'AW.Room' if room else 'AX.Range' if new1 or new2 else 'AX.Spread' if new3 else 'AX.Bridge' if bridge else 'fora'
 return dict(perfil=json.dumps([r,a,v],separators=(',',':')),r=r,a=a,d=d,t=t,n=n,q=q,h=h,Sorted=int(book),Room=int(room),Range=int(new1 or new2),Spread=int(new3),Bridge=int(bridge),Cluster=int(cluster),via=via)
def grid():
 for r in range(7,33):
  for t in range(1,9):
   for a in [r+1,r+2*t+4]:
    for i in range(r,r+a-2):
     yield evaluate(r,a,[i,r+a],t)
def robust():
 for r in range(10,34):
  a=r+5
  for t in (1,2,4,8):
   for i in range(r,r+7):
    for j in [0,r//2,r-1,r+1,r+4,r+6]:
     yield evaluate(r,a,[i,j,r+a],t)
def summary(rs):return len(rs),dict(collections.Counter(x['via'] for x in rs))
p2=list(grid())
p3=list({o['perfil']:o for o in robust()}.values())
rows=p2+p3
assert len(rows)==len(set(x['perfil'] for x in rows))
print('F4, p=2',summary(p2))
print('F4, p=3',summary(p3))
print('F4',summary(rows))
print('first failure',next(x for x in rows if x['via']=='fora'))
assert all(x['via']!='fora' for x in p2)

if len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator='\n');w.writeheader();w.writerows(rows)
else:
 with Path(__file__).with_name('sample_AX.csv').open() as f:assert list(csv.DictReader(f))==[{k:str(v) for k,v in x.items()} for x in rows]
