"""Run from the source directory. Standard output is a CSV of checks."""
from itertools import permutations
import csv,sys
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['family','key','p1','p2','p3','p4'])
for m in range(3,6):
 for mask in range(1<<(m*(m-1)//2)):
  win=[0]*m
  for i in range(m):
   for j in range(i):
    if (mask>>(i*(i-1)//2+j))&1:win[i]|=1<<j
    else:win[j]|=1<<i
  pre=[sum(1<<j for j in range(m) if win[j]>>i&1) for i in range(m)]
  checks=0
  for x in range(m):
   for y in range(m):
    q=pre[x]&pre[y]
    for K in range(1<<m):
     roots=[r for r in range(m) if K&q&(1<<r) and not pre[r]&K&q]
     assert len(roots)<=1
     checks+=1
  trans=cyc=0
  for r,x,y in permutations(range(m),3):
   if bool(win[r]>>x&1)==bool(win[r]>>y&1):
    assert any((win[i]&(1<<j)) and (win[i]&(1<<k)) for i,j,k in [(r,x,y),(x,y,r),(y,r,x)])
   if pre[r]&pre[x]&pre[y]:continue
   if any((win[i]&(1<<j)) and (win[i]&(1<<k)) for i,j,k in [(r,x,y),(x,y,r),(y,r,x)]):trans+=1
   else:cyc+=1
  out.writerow(['local',f'{m}-{mask}',m,checks,trans,cyc])
for n in range(39358,49358):
 m=2*n-2;k=4373
 # Both endpoints of the full interval for a, including equal arms.
 a=(n+1)//3
 z=n//2
 spare=a-k-2*(m//36)-m//18
 slack=(k+1)*(m-k-2*z+1)*(m//18+1)*(m//36+1)-3*m*m*(m-k)
 assert spare>=0 and slack>0
 out.writerow(['budget',n,a,z,spare,slack])
