"""LKS-05. Independent finite checks. Standard Python 3 only."""
from collections import Counter
def enc(a):
 n=len(a)
 z=''.join('1' if i in a[j] else '0' for j in range(n) for i in range(j))
 z+='0'*(-len(z)%6)
 return chr(63+n)+''.join(chr(63+int(z[j:j+6],2)) for j in range(0,len(z),6))
def edge(g,i,j):
 assert i!=j and i not in g[j]
 g[i].add(j);g[j].add(i)
def signature(t):
 def rooted(i,p):return '('+''.join(sorted(rooted(j,i) for j in t[i] if j!=p))+')'
 return min(rooted(i,None) for i in range(len(t)))
def trees():
 d={'()':[set()]}
 for n in range(1,12):
  e={}
  for t in d.values():
   for i in range(n):
    w=[a.copy() for a in t]+[set()];edge(w,i,n)
    e.setdefault(signature(w),w)
  d=e
 assert len(d)==551
 return list(d.values())
def spider():
 t=[set() for i in range(12)]
 j=1
 for length in [3,4,4]:
  v=0
  for _ in range(length): edge(t,v,j);v=j;j+=1
 return t
def old():
 t=[set() for i in range(12)]
 for i in range(9):edge(t,i,i+1)
 edge(t,4,10);edge(t,5,11)
 return t
H=set(range(20));L=set(range(20,40))
def host(t,mode='regular'):
 g=[set() for _ in range(40)]
 if mode=='p5':
  for i in range(20):
   for j in range(max(0,i-5),i):edge(g,i,j)
  z=0
  for i in range(20):
   for _ in range(11-len(g[i])):edge(g,i,20+z%20);z+=1
  assert z==50
 else:
  for i in range(20):
   for u in range(1,t//2+1):edge(g,i,(i+u)%20)
   if t%2 and i<10:edge(g,i,i+10)
  if mode=='regular':
   for i in range(20):
    for j in range(11-t):edge(g,i,20+(i+j)%20)
  else:
   ds={'uneven':[9]*4+[4]*16,'cut':[7]*4+[4]*8+[3]*4+[2]*4}[mode]
   z=0
   for j,d in enumerate(ds):
    for _ in range(d):edge(g,z%20,20+j);z+=1
   assert z==(11-t)*20
 assert H=={i for i,a in enumerate(g) if len(a)>=11}
 assert min(len(g[i]&H) for i in H)==t and all(len(g[i])==11 for i in H)
 return g
def order(t,r):
 ls=[r];p={r:r};ds={r:0}
 for i in ls:
  for j in sorted(t[i]):
   if j in p:continue
   ls.append(j);p[j]=i;ds[j]=ds[i]+1
 assert len(ls)==12 and sum(map(len,t))==22
 return ls,p,ds
def check(g,t,f):
 assert len(f)==len(set(f))==len(t)
 assert all(f[i] in g[f[j]] for i in range(len(t)) for j in t[i])
def mix(g,t,w):
 s0=order(t,0)[2]
 A={i for i,d in s0.items() if d%2==0};B=set(s0)-A
 if len(A)>len(B):A,B=B,A
 C={i for i in B if len(t[i])>=2}
 ls,p,ds=order(t,min(A));s=min(len(C),max(0,len(A)+len(C)-1-w))
 S=set([i for i in ls if i in C][:s])
 K=set().union(*(t[i] for i in S))|S|{ls[0]}
 assert all(p[i] in K for i in K)
 assert len(K-S)<=len(A)-len(C)+s<=11-w or s==0
 f={ls[0]:0}
 for R,P in [(K,None),((A|C)-K,H),(B-C,H|L)]:
  for i in ls:
   if i in f or i not in R:continue
   pool=P if P else (L if i in S else H)
   f[i]=min((g[f[p[i]]]&pool)-set(f.values()))
 a=[f[i] for i in range(len(t))];check(g,t,a)
 return a,dict(a=len(A),m=len(C),s=s,first=sorted(K))
def greedy(g,t):
 ls,p,ds=order(t,0);f={0:0}
 def go(j):
  if j==len(t):return True
  i=ls[j]
  for a in sorted((g[f[p[i]]]&H)-set(f.values())):
   f[i]=a
   if go(j+1):return True
   del f[i]
  return False
 assert go(1)
 a=[f[i] for i in range(12)];check(g,t,a);return a
def tests():
 T=trees()
 for w in range(1,12):
  g=host(w)
  for i,t in enumerate(T):
   f,rec=mix(g,t,w)
   yield 't%02d-%03d'%(w,i),w,enc(g),enc(t),'split',dict(f=f,**rec)
 for key,w,z,t in [('I12',6,'regular',old()),('I14',6,'uneven',old()),('cut',7,'cut',old()),('I15',5,'p5',spider())]:
  g=host(w,z)
  low=[len(g[i]&H) for i in sorted(L)]
  assert sum(low)==220-sum(len(g[i]&H) for i in H)
  if key=='I12': f,_=mix(g,t,w)
  if key=='I14':
   B={i for i in L if len(g[i]&H)>=5}
   assert max(len(g[i]&B) for i in H)<=2
   ls,p,_=order(t,4);S={3,5};K=S|t[3]|t[5];D=K|{i for i in ls if len(t[i])>1}
   assert len(K-S)==4 and len(D)==9
   pos={4:0}
   for R in (K,D-K,set(ls)-D):
    for i in ls:
     if i in pos or i not in R:continue
     P=L if i in S else H if i in D else H|L
     pos[i]=min((g[pos[p[i]]]&P)-set(pos.values()))
   f=[pos[i] for i in range(12)];check(g,t,f)
  if key=='cut':
   assert min(low)==2 and sum(low)==80 and 80>20+20*3-3
   f=greedy(g,t)
  if key=='I15':
   assert max(low)==3 and sum(low)==50 and sum(len(i)>=2 for i in t)==9
   assert all(len(g[i]&set(range(i+1,20)))<=5 for i in H)
   f=greedy(g,t)
  yield key,w,enc(g),enc(t),key,dict(f=f,deg_L=low,cut=sum(low))
if __name__=='__main__':
 rows=list(tests())
 print(len(rows),Counter(q[4] for q in rows));print([x[5] for x in rows[-4:]])
