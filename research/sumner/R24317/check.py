"""Checks of integer budgets, independent of the Lean proofs."""
import csv,sys
w=csv.writer(sys.stdout)
w.writerow(['family','key','inputs_and_values','pass'])
for c in range(1,4097):
    b=2*c+6
    d=b+c
    t=2*b-2
    m=17 if c==1 else 2*d-2 if d<=22 else 2*d-3 if d<=50 else 2*d-4 if d<=110 else (238*d-259)//120
    assert t+1<=m
    if d>=111:
        u=m-17
        assert 4*(u-2*b+3)>=u and 16*(u-b-2*c+2)-33>=4*u
        assert 18*(u-2*b+3)*(16*(u-b-2*c+2)-33)>17*u*(u-1)
    elif d>=23:
        for s,z in ([(b,c)] if d<=50 else [(b,c),(c,b)]):
            k=4 if d<=50 else 7
            assert m<k*s and 2*s+k<=m+3 and m-s<=254 and s+k+6+2*z-2<=m
    L=4*d
    for i in range(7):
        budget=2*d if i<3 else m
        assert budget<=L
        assert i<=3 or i<=4 and 3<=c or i<=6 and 9<=c
        L=(L+budget-2)//2
        if L+i+1<=2*d+2:break
    else:raise AssertionError(c)
    w.writerow(['chain',str(c),c,b,d,m,i+1,L,1])
for e in range(2,19):
 for b in range(2,21-e):
  for f in range(21-e-b):
   for c in range(21-e-b-f):
    n=e+b+c+f+1
    old=int(e-2+b-2+max(e,b)<=n)
    new=int(b<=f+2*c+6 and e<=c+2*f+6)
    assert old<=new
    assert new==int(e-2+b<=e+f+2*c+4 and b-2+e<=b+c+2*f+4)
    w.writerow(['profile',f'{e}-{f}-{b}-{c}',e,f,b,c,n,old,new])
for c in range(1,101):
 b=2*c+7
 t=2*b-2
 # First outdegree below the single-exception case
 h=t-2
 a=b+c
 I=2*(a+b+c)-1-h
 assert I-b+1==2*a-3 and h+2==t
 w.writerow(['limit',str(c),c,b,h,I,I-b+1,2*a-2,0])
