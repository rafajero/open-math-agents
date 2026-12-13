"""Arithmetic checks only. No empirical nonembedding claims."""
import csv,sys
out=csv.writer(sys.stdout)
out.writerow(['family','key','values'])
for k in range(5,261):
    for b in range(2,(k+9)//2+1):
        m=2*b-2
        d=max(0,m-k-4)
        f=d*(d-1)//2
        floor=min(256*(k-2)+k-96,2**(k+8-f)+k)
        assert f<=3 and floor>=677 and b<=k+4
        out.writerow(['width',f'{k}-{b}',k,b,d,f,floor,1])
    for d in range(1,8):
        f=d*(d-1)//2
        if f>k+4:continue
        j=k+7-f
        def test(n):
            l=n-4
            for _ in range(j):
                l=(l+k-4)//2
            return l+j+f>=2*k+5
        n=2**(j+1)+k
        assert test(n) and not test(n-1)
        out.writerow(['short',f'{k}-{d}',k,d,f,j,n,1])
    b=(k+9)//2+1
    d=2*b-2-(k+4)
    f=d*(d-1)//2
    assert f>3
    out.writerow(['edge',k,b,d,f,int(f<=3)])
for d in range(64):
    for l in range(128):
        assert 2*l*d-l*(l-1)<=d*(d+1)
        out.writerow(['support',f'{d}-{l}',d,l,1])
