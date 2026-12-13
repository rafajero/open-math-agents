"""Independent integer budget checks for R24316. Run python3 check.py > tests.csv."""
import csv,sys
out=csv.writer(sys.stdout)
out.writerow(('family','key','a','b','c','m','steps_or_k','last_size','pass'))
def need(x):return max(1,2*x-2)
def test(b,c,original=False):
    d=b+c
    a=d # largest initial common set and worst small-order budget
    key=f'{b}-{c}'
    w=max(need(b),b+need(c))
    if d<=9 and (b,c)!=(7,1):
        assert need(a)+w+max(a,b)<=2*(a+d)+1 and need(a)+need(c)+d<=2*(a+d)+1
        out.writerow(('small',key,a,b,c,0,0,0,1))
        return
    m=15 if (b,c)==(7,1) else 2*d-(2 if d<=22 else 4 if original or d>=51 else 3)
    assert w+1<=m and w+b<=2*d+3
    L=2*(a+d)
    for i in range(6 if original else 7):
        cost=2*d if i<3 else m
        assert cost<=L and (i<5 or d>=32)
        if not original and 2*w+4>3*d and 2*w+2*i>3*d+5:
            assert (b,c,i)==(7,1,3)
            # Only h=9 can miss both estimates. Three disjoint gains >=7 exceed the available space.
            assert [h for h in range(2*d+2-i) if h+i>d+3 and 2*w+i>2*d+1+h]==[9]
            assert 3*7>4*d-1-i-9
        L=(L+cost-2)//2
        if L+i+1<=2*d+2:break
    else:raise AssertionError((b,c,m,L))
    out.writerow(('original' if original else 'chain',key,a,b,c,m,i+1,L,1))
    if d<=22:return
    k=4 if original or d<=50 else 7
    for j,(s,t) in enumerate([(b,c),(c,b)]):
        if j and m==2*d-3:continue
        h=6 if original else 7
        assert 2*s+k<=m+3 and m<k*s and m-s<=2**(h+1)-2
        assert s+k+h+need(t)<=m
        out.writerow(('oldstar' if original else 'star',key+f'-{j}',a,b,c,m,k,m-s-k-h,1))
for d in range(2,84):
    for c in range(1,d//2+1):
        b=d-c
        if b<=2*c+5:test(b,c)
for s in range(6,39):test(s,s,True)
