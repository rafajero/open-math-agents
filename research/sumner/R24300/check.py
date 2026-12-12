"""Check sufficient numerical conditions, not tournaments. Arm labels are (d,p,q)."""
from itertools import product
import json
def tests(x,y):
    arms=[x]*2+[y]*3
    n=1+sum(sum(t) for t in arms)
    a={}
    for d,p,q in arms:
        if d not in a:a[d]=[0,0,0]
        a[d]=[v+w for v,w in zip(a[d],(d,p,q))]
    early=all(q<=2*p for d,p,q in a.values())
    tail=all(d<=2*q for d,p,q in a.values())
    direct=sum(d-2*(p-1) for d,p,q in arms)>=0
    partial=max(sum(d-2*(p-1) if mask>>j&1 else 1-d for j,(d,p,q) in enumerate(arms))
        for mask in range(1,31))
    criteria=[s for s,z in [('early',early),('tail',tail),('expand',direct),('select',partial>=0)] if z]
    # Refined last-parent test from Argument.md, with 2k-1 = 9.
    def deficit(length):
        tot=0
        for d in a:
            qs=sorted((q for t,p,q in arms if t==d),reverse=True)
            viable=[s for s in range(len(qs)+1)
                    if not (d==length and s==len(qs))
                    and not (d*9<=length and s>0)
                    and not (d>length*9 and s<len(qs))]
            tot+=max(s*max(0,d-length//9)-2*sum(qs[:s]) for s in viable)
        return tot
    delay=max(deficit(d) for d in a)
    if delay<=0:criteria.append('delay')
    assert x[0]!=y[0] or criteria
    assert sum(p+q for d,p,q in arms)*3>=n+4
    return dict(key='-'.join(map(str,x+y)),n=n,x=x,y=y,margin=partial,delay=delay,tests=criteria,result='covered' if criteria else 'insufficient')
if __name__=='__main__':
    types=list(product([1,3,7,15,30],[1,4,12,30],[2,7,15,30]))
    for x,y in product(types,repeat=2):
        if 2*sum(x[1:])+3*sum(y[1:])< (2*x[0]+3*y[0]+5+1)//2:continue
        print(json.dumps(tests(x,y)))
