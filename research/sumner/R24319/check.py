"""Arithmetic witnesses only. No tournament enumeration."""
import csv,sys
w=csv.writer(sys.stdout)
w.writerow(['family','key','values','pass'])
for c in range(1,4097):
 a=c+6
 b=4*c+6
 r=c-1
 k=2*r+3
 I=2*a+2*c+1+k
 O=2*b-2-k
 assert 2*(a+c-r+k)-2==I and I-(a+c-r+k)>=max(1,2*r-2)
 assert O>=b+c+max(0,c-2) and b==2*c+8+2*r and a<=c+6
 w.writerow(['four',c,a,b,c,k,I,O,int(b<=2*c+8),1])
for t in range(2,4098):
 a=b=t
 c=1
 n=2*t+2
 r=s=t-2
 assert 2*a<=n and 2*b<=n and a<=c+7+2*r and b<=7+2*s
 assert b<=2*c+8+2*r and a<=c+8+2*s
 w.writerow(['paired',t,a,b,c,n,r,s,int(b<=2*c+8),1])
for c in range(1,101):
 b=2*c+9
 a=b
 k=4
 I=2*a+2*c+1+k
 assert I+1==2*(a+c+k)-2 and b>2*c+8
 w.writerow(['limit',c,a,b,c,I,2*(a+c+k)-2,0])
