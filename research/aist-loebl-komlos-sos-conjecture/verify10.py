"""LKS-10, integer inequalities at the boundary and obstructions at equality.
Run with assertions enabled. These tests are evidence about finite examples.
"""
import json
def profiles(R=140):
    for r in range(3,R+1):
        for leaves in range(2,r):
            k=20*r
            M=k+1-leaves
            rho=r-leaves+(leaves-1)//2
            q=3*rho+leaves-1
            e=M-q
            S=min(q,leaves-1+rho*e//(e-2*q+1))
            assert M>4*q+5*S
            if leaves<=5:
                assert (M-8*leaves+leaves-1)//leaves>=q+rho
                assert M-11*leaves+20>=6*q
            w=min(leaves+1,10)
            for a in range(1,S+1):
                t=(leaves*a+M-8*leaves-1)//(M-8*leaves)
                assert 1<=t<=min(a,leaves)
                u=M-q-2*S+2*a-t+1
                d=leaves+a-t+1
                assert d>=w*t
                assert 4*u*d>3*w*(M-S)*t
                yield (r,leaves,a,k,M,q,S,t,u,d)
def private_cliques():
    for lam in range(2,6):
        for r in [lam+1,12,30,60,120]:
            k=20*r
            h=k-lam
            n=h*(lam+2)
            # X = clique of h vertices. Each vertex has lam+1 private leaves.
            assert h-1>=k-r and (h-1)+(lam+1)==k and n==(lam+2)*h
            # Spider with lam leaves on k edges, lam-1 short legs and a long leg.
            # Exactly k+1-lam positions need distinct images of degree >=2.
            degrees=[lam]+[1]*lam+[2]*(k-lam)
            assert sum(degrees)==2*k and len(degrees)==k+1
            assert sum(d>=2 for d in degrees)>h
            yield dict(q=3,n=n,k=k,graph=f'K_{h} + {lam+1} private leaves per vertex',
                       tree=f'spider with {lam-1} unit legs and one leg of length {k-lam+1}',
                       label='obstruction to non-strict fraction only',r=r,leaves=lam,
                       high=h,nonleaves=k+1-lam)
if __name__=='__main__':
    print('numerical profiles',sum(1 for _ in profiles()))
    print('equality examples',len(list(private_cliques())))
