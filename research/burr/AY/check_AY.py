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
 if q==0:return None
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

def schedule(r,a,p,t):
 # Search two choices of C at each shift. Each success is a witness for Test.
 # For fixed C, prices are nonnegative and monotone in the permitted loss.
 c=r+a+1;h=max(0,(r-1)//2-len(p))
 def solve(s,C,i):
  k=i+s
  def rank(l):return r+s<=i+2*(t+l) or (i==r and s<=2*(t+l)+2)
  end=min(k+t,max(i,r)+2*t)+h
  left=max(i+1,end+1-s)
  right=min([c,c+i+1-r]+[j+2*t+4+i-r for j in p if k<j<c-1])
  for l in range(len(p)):
   if i<r and not (1<=l and (C+1<=2*(r+l) or i+s<=r+t+2*l)):continue
   if i<r and C>=r-1+i+s:return l,False
   if rank(l):return l,False
   if end<c and left<=right and rank(l+right-left):
    assert i<left<=right<=c and r+right<=c+i+1 and end<left+s
    assert all(j<=k or r+right<=j+2*t+4+i for j in p if j<c-1)
    return l,True
  return len(p),False
 uses=set()
 for s in range(t,t+h+1):
  for C in (2*r+s+1,2*r+1):
   sol=[solve(s,C,i) for i in p]
   if all(v<=j for j,(v,_) in enumerate(sorted(sol))):
    assert all(v<=sum(w<v for w,_ in sol) for v,_ in sol)
    if C==2*r+1:uses.add('cap')
    if any(x for _,x in sol):uses.add('jump')
    break
  else:return False,str(s)
 return True,'+'.join(sorted(uses)) or 'ranks'
def check(x,group):
 y=dict(x);r,a,v=json.loads(y['perfil']);t=y['t'];c=r+a+1;p=v[:-t];h=y['h']
 assert t and v[-t:]==[c]*t
 wide=h<=3 or (r+t+2*h<=c and r+h+2*t+3<c and all(i<=r+3 or (r+h<=i+t+2 and r+2*h<=i+t+5) for i in p if i<c-1))
 ok,method=schedule(r,a,p,t)
 via='AX' if y['via']!='fora' else 'AY.Range' if wide else 'AY.Test' if ok else 'fora'
 return dict(y,grupo=group,RangeAY=int(wide),TestAY=int(ok),metodo_ou_s=method,atual=via)
seen=set()
def collect(profiles,group):
 for x in profiles:
  if x is None or x['perfil'] in seen:continue
  seen.add(x['perfil'])
  yield check(x,group)
def additional():
 for r in range(25,50,2):
  for a in (r//2+9,r+5):
   for t in (1,6):
    for v in ([r+1],[r-6,r+7],[r,r+8],[r//2,r+7],[0,r]):
     yield evaluate(r,a,list(v)+[r+a],t)
def summary(rows):return len(rows),dict(collections.Counter(x['atual'] for x in rows))
p2=list(collect(grid(),'AX2'));p3=list(collect(robust(),'AX3'))
extra=list(collect(additional(),'AY'))
rows=p2+p3+extra
for rs in [p2,p3,extra,rows]: print(summary(rs))
assert len(p2)==10192 and len(p3)==3744
assert sum(x['via']=='fora' for x in p3)==1935 and not any(x['atual']=='fora' for x in p2+p3)
outs=[x for x in extra if x['atual']=='fora']
print('first miss in two-cap search',outs[0])
for b in range(12,25):
 r=2*b+1;a=b+9;c=r+a+1
 x=check(evaluate(r,a,[r+1,c-1],6),'AY')
 assert x['atual']=='fora' and x['perfil'] in seen
if __name__=='__main__' and len(sys.argv)>1:
 with open(sys.argv[1],'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator='\n');w.writeheader();w.writerows(rows)
else:
 with Path(__file__).with_name('sample_AY.csv').open() as f:assert list(csv.DictReader(f))==[{k:str(v) for k,v in x.items()} for x in rows]
