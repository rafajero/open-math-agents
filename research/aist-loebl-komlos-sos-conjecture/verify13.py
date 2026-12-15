"""LKS-13, integer margins at k=16r and k=13r. Run with assertions enabled.
Each (r, leaves) is a profile. The degree parameter ranges from 2 to leaves.
The formulas in the proof, not a finite search, justify the universal bounds.
"""
def check(r,l,D):
    assert 2<=D<=l<r
    k=16*r
    M=k+1-l
    rho=r-l+(D+1)//2
    q=3*rho+l-4
    e=M-q
    S=min(q,D-1+(rho-1)*e//(e-2*q+1))
    C=2*max(S,l)
    margins=(2*q-C,M-2*(rho+q+C),M-4*q-8*l+5*D-1,M-4*(q+rho),
             M-2*(2*q+2*l+rho)-1,M-2*q-4*S-1,
             M-3*q-2*l-4*rho-l-2,M-4*l-2*(4*rho+l+1)-1)
    assert min(margins)>=0,(r,l,D,q,S,C,margins)
    if l<=4:
        assert M-8*l>l*(q+rho-1)
        assert M-11*l+20>=4*q
    else:
        # Minimum a for each attained t; weight is increasing at fixed t.
        for t in range(1,(l*S+M-8*l-1)//(M-8*l)+1):
            a=(t-1)*(M-8*l)//l+1
            assert 1<=t<=min(a,(l+1)//2) and a<=S
            assert l+a-t+1>=6*t
    return margins
def host(r,l):
    M=13*r+1-l
    rho=r-l
    q=3*rho+l-1
    e=M-q
    S=min(q,l-1+rho*e//(e-2*q+1))
    margins=(M-8*l-1-4*q,M-2*q-2*q-l-rho-1,M-3*q-2*l-4*rho-2,
             M-q-1-rho-2*q,8*r-(q+2*S+l-2))
    assert min(margins)>=0,(r,l,margins)
    return margins
def run():
    for r in range(3,142):
        for l in range(2,r):
            sub=[check(r,l,D) for D in range(2,l+1)]
            yield (r,l,len(sub),[min(x) for x in zip(*sub)],host(r,l))
if __name__=='__main__':
    profiles=list(run())
    print(len(profiles),'profiles,',sum(p[2] for p in profiles),'degree subcases')
    print('minimum margins for each inequality')
    for j in (3,4):
        print([min(x) for x in zip(*(p[j] for p in profiles))])
