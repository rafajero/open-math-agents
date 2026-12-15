"""LKS-08. Checks of numerical margins and of an obstruction to the connected-host lemma.
Python 3 with assertions enabled. These checks do not test the conjecture on all graphs.
"""
import json
def profiles():
 for r in range(3,65):
  for lam in range(2,r):
   d=r-lam
   # Least M permitted by Section 2, largest missing bunch b.
   M=7*r*r;m=M+1-d;b=lam-1;f=m-b
   E=7*r*r-4*r
   assert f>2+(lam-2)+d+(2*d+lam-2)+3*(b-1)
   assert f-3*d-lam>=E
   assert b+3*d+lam<=3*r
   assert E-1-d>=E/2 and E/2-1-d-3*r>=r*r
   assert 1+(lam-1)*(2*r-lam)<=r*r
   J=m-r*r
   assert J-7*lam>=12*r
   fixed=1+lam+3*(3*d+lam+2*(b-1))
   assert fixed<=10*r-12<E/2
   assert E/2-r*r-1>lam
   assert J-11*r>2*lam*d+lam+1
   k=8*r*r
   assert k+1-lam>=M and k>=4*r*(2*lam-3)
   h=M-d
   assert 3*(h-2*(d-1))>h-(d-1)
   assert M-3*d>2*lam*d+lam+1
   yield dict(label='quadratic margins',q=3,k=k,r=r,leaves=lam,d=d,M=M)
def bridges():
 for t in range(3,31):
  M=t*t+1;c=M-t-1;n=2*c;d=t+1
  assert n>=M and c-1==M-1-d
  # An actual tree, each non-root edge indexed by its child.
  parents=[None]
  for arm in range(t):
   for j in range(t):parents.append(0 if j==0 else len(parents)-1)
  sizes=[1]*M
  for j in range(M-1,0,-1):sizes[parents[j]]+=sizes[j]
  assert sizes[0]==M and max(sizes[1:])==t
  assert all(max(q,M-q)>c for q in sizes[1:])
  yield dict(label='bridge obstruction to auxiliary lemma',q=4,k=M-1,n=n,graph='two K%d joined by one bridge'%c,tree='spider %d x %d'%(t,t),copy=0,t=t,delta=c-1,d=d,r=t+d)
if __name__=='__main__':
 assert __debug__
 results=list(profiles())+list(bridges())
 print(len(results)-28,'numerical profiles, 28 bridge examples')
 import sys
 if len(sys.argv)>1:
  with open(sys.argv[1],'w') as out:json.dump(results,out)
