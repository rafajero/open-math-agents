"""LKS-09. Construct embeddings on explicit families; no enumeration of all hosts.
Every host is described by formulas. Class g consists of vertices g*h through
(g+1)*h-1, first r high classes, then r low classes. Python 3, assertions on.
"""
from hashlib import sha256
from math import ceil
import json, sys

def example(r, leaves, kind, factor):
 k=factor*r
 assert k%leaves==0 and r>leaves+2
 arm=k//leaves
 h=k-r+3
 H=r*h
 M=1+leaves*(arm-1)
 s=M-h
 assert s>0
 # High classes are cliques with the cycle of consecutive indices deleted.
 # In local mode each low sees r consecutive highs in its own class.
 # In shared mode every low sees the same index in every high class.
 def adj(x,y):
  if x>y:x,y=y,x
  a,i=divmod(x,h);b,j=divmod(y,h)
  if a>=r:return False
  if b<r:return a==b and (i-j)%h not in (0,1,h-1)
  return (a==b-r and (i-j)%h<r) if kind=='local' else i==j
 # By cyclic symmetry these degrees are constant on each side.
 assert h>r>=3 and h-3+r==k and r<k and H*2>=k+1
 def pos(g,t):return 1+g*arm+t-1 if t else 0
 def parent(i):return i-1 if (i-1)%arm else 0
 graph=[[] for i in range(k+1)]
 for i in range(1,k+1):
  p=parent(i);graph[i].append(p);graph[p].append(i)
 core=[i for i in range(k+1) if not i or i%arm!=0]
 assert len(core)==M
 f={}; external=set()
 if kind=='local':
  choices=[(g,t) for g in range(leaves) for t in range(3,arm-3,4)]
  assert len(choices)>=s
  for j,(g,t) in enumerate(choices[:s]):
   f[pos(g,t-1)]=2*j
   f[pos(g,t)]=H+2*j
   f[pos(g,t+1)]=2*j+1
 else:
  # Cut at the third position. Each contact uses a different low witness.
  need=ceil(s/(arm-3))
  assert need<=ceil(min(s,leaves)/2)
  for g in range(need):
   f[pos(g,2)]=g;f[pos(g,3)]=H+g
   for t in range(4,arm):
    f[pos(g,t)]=(g+1)*h+(g+2*(t-4))%h
   external.update(pos(g,t) for t in range(3,arm))
 freepool=iter(sorted(set(range(h))-set(f.values())))
 f[0]=next(freepool)
 free=set(core)-set(f)
 for i in sorted(free):f[i]=next(freepool)
 # Repair all conflicts by exchanges with an unfixed position.
 count=0
 for i in core:
  if i==0:continue
  p=parent(i)
  if adj(f[i],f[p]):continue
  x=i if i in free else p
  assert x in free
  for z in free:
   if z==x or z in graph[x]:continue
   if not all(adj(f[z],f[v]) for v in graph[x] if v in f):continue
   if not all(adj(f[x],f[v]) for v in graph[z] if v in f):continue
   f[x],f[z]=f[z],f[x];count+=1;break
  else:raise AssertionError('exchange')
 used=set(f.values())
 assert len(f)==len(used)==M
 # Restore the leaves (every parent is high).
 for g in range(leaves):
  x=pos(g,arm);p=f[parent(x)]
  assert p<H
  a,i=divmod(p,h)
  for j in range(r):
   y=H+(a*h+(i-j)%h if kind=='local' else j*h+i)
   if y not in used and adj(p,y):f[x]=y;used.add(y);break
  if x not in f:
   y=next(v for v in range(a*h,(a+1)*h) if v not in used and adj(p,v))
   f[x]=y;used.add(y)
 assert len(f)==len(used)==k+1 and all(0<=y<2*H for y in used)
 assert all(adj(f[i],f[parent(i)]) for i in range(1,k+1))
 vec=[f[i] for i in range(k+1)]
 return dict(q=2,k=k,n=2*H,graph=kind+' cyclic h='+str(h)+' r='+str(r),tree='spider %d x %d'%(leaves,arm),copy=1,r=r,factor=factor,swaps=count,sha=sha256(json.dumps(vec).encode()).hexdigest(),label='witness '+kind,cuts=0 if kind=='local' else need)
def tests(factor):
 for r in (8,12,24,48,96,240,600,1200):
  for lam in sorted(set([2,r//2]+([3] if factor*r%3==0 else []))):
   for kind in ('local','shared'):
    yield example(r,lam,kind,factor)
def margins():
 # Use integer arithmetic, doubling or quadrupling comparisons where necessary.
 for r in range(3,601):
  for l in range(2,r):
   k=20*r
   M=k+1-l
   rho=r-l+(l-1)//2
   q=3*rho+l-1
   assert 2*rho>=l and 2*rho<=2*r-l and 2*l<=q and 2*q<=6*r-l
   assert M>=19*r
   # Spacing, residual, growth in a forest, uncovered majority.
   bounds=(M-4*q-8*l,M-2*rho-6*q,M-4*(q+rho),M-2*(3*q+l))
   assert min(bounds)>=0
   assert 2*(2*q+2*l+rho)<M
   assert min(2*(M-3*q-2*l),M-4*l)>2*(4*rho+l+1)
   assert M-q-1-rho>=2*q
   assert 2+(l-2)+rho+(2*rho+l-2)+3*(l-2)<M+1-rho-(l-1)
   assert M-8*l>=max(2*q,2*l)
   assert 4*q<=M
   yield (r,l,k,M,rho,q,*bounds)
if __name__=='__main__':
 assert __debug__
 print(sum(1 for row in margins()),'inequality profiles for the written bound')
 a=list(tests(int(sys.argv[1]) if len(sys.argv)>1 else 20))
 print(len(a),'copies;',sum(x['swaps'] for x in a),'exchanges;',max(x['cuts'] for x in a),'cuts at once')
 if len(sys.argv)>2:
  with open(sys.argv[2],'w') as out:json.dump(a,out)
