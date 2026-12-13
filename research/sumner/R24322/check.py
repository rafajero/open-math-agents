"""Boundary checks for R24322. No enumeration of trees."""
import csv,sys
w=csv.writer(sys.stdout)
w.writerow(['family','key','values'])
for k in range(5,261):
    j=(k+19)//3
    def cut(i):
        return (1<<i)*(k+22-3*i)+k-96
    best=cut(j)
    assert best==max(cut(i) for i in range(5,j+1))
    def fits(n):
        l=n-4
        for i in range(j):
            l=(l+k+max(0,2*i-9)-4)//2
            if l+i+1<2*k+5:return False
        return True
    assert fits(best) and not fits(best-1)
    w.writerow(['order',k,j,best,1])
    for b in range(2,(k+6)//2+2):
        m=2*b-2
        ok=m<=k+4
        assert ok==(2*b<=k+6)
        assert m+2*k+4==2*k+2+2*b
        w.writerow(['width',f'{k}-{b}',k,b,m,k+4,int(ok)])
for k in range(5,69):
    for i in range((k+19)//3):
        for h in range(max(0,i-4),2*k+4-i):
            assert i+1+max(h,2*k-1-h)<=2*k+4
            w.writerow(['budget',f'{k}-{i}-{h}',k,i,h,1])
