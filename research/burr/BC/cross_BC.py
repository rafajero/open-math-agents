"""Independent checks of the new profiles. Enumerate m and each jump."""
from pathlib import Path
import itertools,csv,json,collections
def case(r,a,v,t):
 c=r+a+1;p=v[:-t]
 D=tuple(j for j in p if j<c-1)
 if not D: return 'direct',None
 i=max(D)
 h=max(0,(r-1)//2-len(p))
 assert c-1 in p and r+t+h<c
 def count(j,s,l):
  return t+l+1+max(0,j+s-r)//2+int(j==r or s>=2*t+2)
 def window(j,s,W):
  X=j+s
  if r>X or X+1>=c:return False
  if s<W:return True
  g=max(0,c-max(r,j)-h-1-t)
  N=c-1-X
  L=min([s,X+1-r]+[k+X+4-r-c for k in D if X<k])
  w=W-(s-L)
  if L<0 or w<=0:return False
  if N<g:return True
  if g<=0:return False
  return any(t<=m*g<=N+t and (m-1)*N<w+m*g-t for m in range(1,t+1))
 def ok(j,s,l,d):
  return r+s+d<=j+2*(t+l)+2*(j==r) or (r<=j+s<c-1 and count(j,s,l)>s) or window(j,s,count(j,s,l)-d)
 last=False
 for s in range(t,t+h+1):
  if any(all(ok(j,s,l,0) for l,j in enumerate(P,1)) for P in itertools.permutations(D)):continue
  found=False
  for P in itertools.permutations(D):
   if i<r:continue
   l=P.index(i)+1
   if i+s+1>=c:continue
   for d in range(c-i-s+2*t):
    if not all(ok(j,s,k,d) for k,j in enumerate(P,1) if j<i):break
    if (d<c-1-i-s and window(i,s,count(i,s,l)+d-(len(p)-l-1))) or (i+s+1+d<c+s and s<count(i,s,l)+d-(len(p)-l-1)):
     found=last=True
     break
   if found:break
  if not found:return 'outside',s
 return 'last' if last else 'direct',None

C=collections.Counter()
for row in csv.DictReader((Path(__file__).resolve().parent/'sample_BC.csv').open()):
 if row['via'] in ['anterior','checado']:continue
 r,a,v=json.loads(row['perfil']);t=int(row['t']);p=v[:-t]
 assert p.count(r+a)==1 and 1<=len(p)-1<=2 and len(set(p))==len(p)
 mode,w=case(r,a,v,t)
 assert {'outside':'fora','direct':'Packing','last':'Jump'}[mode]==row['via'],(r,a,p,mode,w)
 C[row['grupo'],len(p),mode]+=1
print(C)
