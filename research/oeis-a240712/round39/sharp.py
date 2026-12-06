from math import isqrt,prod
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
for z in (5,7,11,13):
    W=prod(r for r in range(2,z+1) if prime(r))
    k=next(r for r in range(z+1,2*z+2) if prime(r))
    t=next(m for m in range(W,10000*W+1,W) if m>k*k+z and prime(m-k*k))
    assert all(prime(x) for x in range(2,k*k) if t-x>z and prime(t-x))
    print(z,k,t,t-k*k,k*k)
