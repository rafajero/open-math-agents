"""R24307. Emit one JSON record per tournament or profile on stdout."""
from itertools import combinations,product
from collections import Counter
import sys
import json

stats=Counter()
def emit(group,data,status):
    stats[group,status]+=1
    print(json.dumps([group,*data,status],separators=(',',':')))

def tournament(n,mask):
    V=set(range(n));wins=[set() for _ in V]
    for k,(i,j) in enumerate(combinations(range(n),2)):
        if (mask>>k)&1:i,j=j,i
        wins[i].add(j)
    y=max(V,key=lambda v:len(wins[v]))
    W=wins[y];X=V-W-{y}
    P={min(x for x in W if z in wins[x]) for z in X}
    for x in sorted(W-P):
        if len(P)==len(X):break
        P.add(x)
    L=sorted(W-P)
    assert len(L)%2==1
    for x,z in zip(L[::2],L[1::2]):
        P.add(x if z in wins[x] else z)
    P.add(L[-1])
    Z=V-P-{y}
    assert len(P)==n//2 and P<=W and len(Z)==n//2-1
    assert all(any(z in wins[x] for x in P) for z in Z)
    return y,sorted(P)

def cost(xs):
    m=e=0
    for b in sorted(xs):
        e=max(e,b-2-m)
        m+=b
    return m+e

def test(k,d,p,q,i,j):
    # k copies, each with i incoming and j outgoing extra leaves at first vertex
    b=d+2+2*(p+q)+i+j
    N=k*b+37+71
    A=cost([b]*(k-1)+[37,71])
    B=cost([b-1-i-j])
    # If more than four neighbors are needed, delete low-degree candidates
    # before applying half, but retain them as possible side positions.
    loss=((2*i+1 if i+1>4 else 0)+(2*j-1 if j>4 else 0)+1)//2
    width=(i*(i+1)+j*(j+1))//2
    slackA=N-loss-1-i-j-A
    slackB=N-loss-1-width-B
    return [N+1,b,A,B,slackA,slackB]

if __name__=='__main__':
    for n in (2,4,6):
        for mask in range(1<<(n*(n-1)//2)):
            emit('tour',[n,mask,*tournament(n,mask)],'ok')
    for q in range(26,101):
        row=test(5,8,9,q,0,0)
        assert row[0]==10*q+249 and min(row[-2:])>=0 and 5*row[1]<=row[0]-1
        emit('old',[q,row],'covered')
    for k,q,i,j in product((2,3,4,5),(26,50,100,200,400,1000),range(16),range(16)):
        row=test(k,16,22,q,i,j)
        label='open' if min(row[-2:])<0 else 'direct' if i<=3 and j<=4 else 'screened'
        if label=='open' and q>=200:
            assert row[3]+row[5]>=4*q+21 and (4*q-100)*(2*q-171)>(2*q+73)*(q+37)
            label='handle'
        emit('joint',[k,q,i,j,row],label)
    print(stats,file=sys.stderr)
