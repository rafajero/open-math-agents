"""Endpoint certificates and an exactly checked two-prime regression case."""
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'round11'))
from verify import edges

def hit(e,q,a,b):
    x,j=e
    return a in (x%q,(x+6)%q) or b in ((x+6*j)%q,(x+6*j+12)%q)

def masks(es,q):
    return {(a,b): sum(1<<i for i,e in enumerate(es) if hit(e,q,a,b))
            for a,b in product(range(q),repeat=2)}

def small_core(es,q):
    full=(1<<len(es))-1
    missed=[full^m for m in set(masks(es,q).values())]
    for size in range(1,len(es)+1):
        for inds in combinations(range(len(es)),size):
            test=sum(1<<i for i in inds)
            if all(test&m for m in missed): return [es[i] for i in inds]

def endpoints(P,n,s,B,L,q):
    for t in (s-1,s+L-B):
        old=edges(P,n,t,B)
        core=small_core(old,q)
        assert core
        print('q, start, core relative to void start:',q,t,[(x-s,j) for x,j in core])
    for t in range(s,s+L-B):
        es=edges(P,n,t,B)
        assert (1<<len(es))-1 in masks(es,q).values()
    print('consecutive vulnerable starts:',L-B)

def joint():
    P,n,s,B=510510,4447,133027,631
    es=edges(P,n,s,B)
    m19,m23=masks(es,19),masks(es,23)
    full=(1<<len(es))-1
    assert full not in m19.values() and full not in m23.values()
    answers=[(a,b) for a,v in m19.items() for b,w in m23.items() if v|w==full]
    print('joint',len(es),len(answers),answers[:1])
    assert answers
    (a,b),(c,d)=answers[0]
    # Construct the actual CRT lift from the residue parameters.
    Q=19*23
    crt=lambda u,v: u+19*((v-u)*pow(19,-1,23)%23)
    h=(-crt(a,c)*pow(P,-1,Q))%Q
    k=((crt(b,d)-2*n-12+h*P)*pow(P,-1,Q))%Q
    N=n+k*(P//2);S=s+h*P
    while 2*N-18-(S+B)<2:N+=P*Q//2
    assert not edges(P*Q,N,S,B)
    print('positive lift (target, start, width):',N,S,B)

if __name__=='__main__':
    for case in [(2310,313,1088,210,234,13),(30030,4723,21944,390,498,17),(510510,2696,494862,624,780,19)]:
        endpoints(*case)
    joint()
