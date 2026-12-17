from enum77 import *
import json
def read(line):
 a=iter(map(int,line.split()));n=next(a)
 r=tuple(next(a) for _ in range(next(a)))
 cols=[tuple(next(a) for _ in range(next(a))) for j in range(3)]
 q=[{16*j+next(k for k,v in enumerate(z) if v>>i&1) for j,z in enumerate(cols)} for i in range(n)]
 return n,r,q,cols
def verify():
 ss=set();count=Counter();good=Counter();f=open('ok','w')
 for l in open('leaves'):
  a=list(map(int,l.split()));n,m=a[:2];r=tuple(a[2:2+m]);p=2+m;v=[]
  for j in range(3):
   v+=a[p+1:p+1+a[p]];p+=1+a[p]
  key=(r,tuple(sorted(v)))
  if key in ss:continue
  ss.add(key)
  n,r,q,c=read(l)
  R=rows(r+(31,),n)
  assert all(u.bit_count() in (3,4) for u in r) and all(len(t)==4 for t in R)
  assert all(len(a&b)==len(y&z)+1 for (a,b),(y,z) in zip(combinations(R,2),combinations(q,2)))
  count[n]+=1
  if covers(r,q):
   print(l,end='',file=f)
   good[n]+=1
 print('distinct supports, then simultaneous',count,good)
if __name__=='__main__':verify()
