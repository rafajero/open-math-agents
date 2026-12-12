import json
from itertools import product
from collections import Counter
counts=Counter()
def run(kind,b,r,d,h,children):
    t=len(children)
    p=sum(x for x,y in children)
    q=h+sum(y for x,y in children)
    delta=r+1 if r else 0
    c=1+b*(d+t)
    P=3*r+b*p
    Q=b*q
    T=b*t
    L=2*P+c-T-delta-1
    assert L>=0 and L+c+T-1+2*Q+delta==2*(c+P+Q)-2
    if q<=2*p:
        mode='prefixo'
        x=y=0
        for u,v in sorted(children,key=lambda z:z[1]-2*z[0]):
            x+=u
            y+=v
            assert y<=2*x
        assert y+h<=2*x
    elif d+t<=2*q:
        mode='reserva'
        for k in range(b+1):
            assert k*(d+t)<=2*k*q+delta
    else:
        mode='expansao'
        assert 2*b*(p-t)<=b*(d+t)
    counts[kind,mode]+=1
    print(json.dumps([kind,b,r,d,h,children,mode],separators=(',',':')))
for b,m,d in product((3,4,8),range(1,9),range(1,161)):
    run('6m+1',b,2,d,6*m+1,[(2*m,m)]*2)
for r,d,h,t,p,q in product((0,1,2,9),(1,5,30,150),(0,1,13,60),(1,2,4,7),(1,4,11),(1,3,10)):
    run('geral',3,r,d,h,[(p,q)]+[(q,p)]*(t-1))
import sys
print(counts,file=sys.stderr)
