"""Sufficient-condition checker for Burr F4. No host sampling.
The prior CSV comes from check_BB.py. Rescore the remaining profiles
at every integer s with a separate price arrangement for each s.
Independent small checks at the end concern only intervals.
"""
import hashlib,collections,csv,itertools,json,sys
from pathlib import Path
here=Path(__file__).resolve().parent
old=here/'sample_BB.csv'
if not old.exists():old=here.parent/'BB/sample_BB.csv'
assert hashlib.sha256(old.read_bytes()).hexdigest()=='c7b3aff07ec5d10dcb5e16702a2c8dc339b3042e7009fcb8f7f23dbc8701b493'
def enough(n,g,t,width):
 if width<=0:return False
 if n<g:return True
 if g<=0:return False
 m=max(1,(t+g-1)//g)
 return m*g-t<=n and (m-1)*n<width+m*g-t
def assigns(r,a,t,p,h,s,*,use_extra=False):
 c=r+a+1
 sites=tuple(sorted(i for i in p if i<c-1))
 def accepts(i,cost,change=0,added=0):
  if r+s+change<=i+2*(t+cost)+2*(i==r):return True
  x=i+s
  if x<r or x+1>=c:return False
  L=min([s,x+1-r]+[j+x+4-r-c for j in sites if x<j])
  
  val=t+cost+1+(x-r)//2+int(i==r or 2*t+2<=s)
  if val>s:return True
  width=val+added-change
  if width>s:return True
  if L<0:return False
  g=max(0,c-(max(r,i)+h+1+t))
  return enough(c-1-x,g,t,width-(s-L))
 # Give the source price zero. Try every permutation for the other requests.
 assert len(sites)+1==len(p) and len(sites)<=2
 if any(all(accepts(i,l) for l,i in enumerate(order,1)) for order in itertools.permutations(sites)):
  return 1
 if use_extra and sites and sites[-1]>=r and sites.count(sites[-1])==1 and min(sites)>=r:
  i=sites[-1]
  N=c-1-i-s
  if N<=0:return 0
  for order in itertools.permutations(sites):
   l=order.index(i)+1
   exc=len(p)-l-1
   for j in range(exc+1,N+2*t+1):
    if not all(accepts(v,l0,change=j) for l0,v in enumerate(order,1) if v<i):break
    if j>=N:
     if j<N+s and t+l+1+(i+s-r)//2+int(i==r or 2*t+2<=s)+j-exc>s:return 2
    elif accepts(i,l,added=j-exc):return 2
 return 0
def calc(sig,t,h,extra):
 r,a,v=json.loads(sig);c=r+a+1;p=v[:-t]
 assert v[-t:]==[c]*t and c-1 in p and h==max(0,(r-1)//2-len(p))
 if r<4 or r+t+h>=c or t==0:return 'fora'
 how=1
 for s in range(t,t+h+1):
  got=assigns(r,a,t,p,h,s,use_extra=extra)
  if not got:return 'fora'
  how=max(how,got)
 return ['fora','Packing','Jump'][how]
def window_checks():
 from windows_BC import counts,hits
 assert hits([1,2,4,5],3,2)==list(range(5))
 for N,g,e,cap,peak in counts(10):
  assert not enough(N,g,e+1,cap) and enough(N,g,e+1,cap+1)
  yield dict(perfil=json.dumps(['interval',N,g,e],separators=(',',':')),grupo='window',t=e+1,h='',anterior='',via='checado',maximo=cap,observado=peak)
def main(extra=True):
 rows=[]
 with old.open() as f:
  for r in csv.DictReader(f):
   t=int(r['t']);h=int(r['h'])
   prior=r['via']!='fora'
   via='anterior' if prior else calc(r['perfil'],t,h,extra)
   rows.append(dict(perfil=r['perfil'],grupo='BB',t=t,h=h,anterior=int(prior),via=via,maximo='',observado=''))
 assert len(rows)==17155
 print('profiles',collections.Counter(x['via'] for x in rows))
 assert sum(r['via']=='anterior' for r in rows)==16726
 print('pivot range',[(v,len(u),min(u),max(u)) for v in ('Packing','Jump','fora') if (u:=[(json.loads(x['perfil'])[0]-1)//2 for x in rows if x['via']==v and len(json.loads(x['perfil'])[2])==x['t']+2])])
 assert collections.Counter(x['via'] for x in rows)=={'anterior':16726,'Packing':301,'Jump':128}
 # Extend the fixed pivot family using two specific choices of jump.
 # Failure here records failure of these tests alone.
 for b in range(161,321):
  r=2*b+1;a=b+19;c=r+a+1
  sig=json.dumps([r,a,[r,c-1]+[c]*16],separators=(',',':'))
  misses=[]
  for s in range(35,b+15):
   N=a-s; W=19+s//2
   assert N>=5
   if W+N+32<=s and not enough(N,5,16,W+N-1):
    misses.append(s)
  assert bool(misses)==(b==298 or b>=301)
  if b==298:assert 245 in misses
  rows.append(dict(perfil=sig,grupo='boundary',t=16,h=b-2,anterior=0,via='fora' if misses else 'Jump',maximo='',observado=''))
 print('extension',collections.Counter(x['via'] for x in rows if x['grupo']=='boundary'))
 rows.extend(window_checks())
 assert len(rows)==len(set(z['perfil'] for z in rows))==17700
 if len(sys.argv)>1:
  with open(sys.argv[1],'w',newline='') as f:
   w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
 else:
  with (here/'sample_BC.csv').open() as f:
   assert list(csv.DictReader(f))==[{k:str(v) for k,v in x.items()} for x in rows]
if __name__=='__main__':main()
