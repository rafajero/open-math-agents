"""One test per oriented root. Test trees and numerical criteria, not hosts."""
import json
from itertools import product
def case(d,p,q):
    n=1+5*(d+p+q)
    arcs=set()
    V=set(range(n))
    for i in range(5):
        a=i*(d+p+q)+1
        tip=a+d-1
        arcs.add((0,a))
        arcs.update((x,x+1) for x in range(a,tip))
        arcs.update((x,tip) for x in range(tip+1,tip+1+p))
        arcs.update((tip,x) for x in range(tip+1+p,tip+1+p+q))
    assert len(arcs)==n-1
    N={x:set() for x in V}
    for u,v in arcs:
        N[u].add(v)
        N[v].add(u)
    assert sum(len(t)==1 for t in N.values())==5*(p+q)
    assert sum(sum(y==x for _,y in arcs)>1 and sum(y==x for y,_ in arcs)>1 for x in V)>=5
    for rev,r in product([False,True],range(n)):
        E={(v,u) for u,v in arcs} if rev else arcs
        I={r}
        order=[r]
        par={r:None}
        for u in order:
            for v in N[u]-{par[u]}:
                assert v not in par
                par[v]=u
                order.append(v)
                if u in I and (v,u) in E: I.add(v)
        assert len(order)==n
        ind={x:sum((v,x) in E for v in N[x]-{par[x]}) for x in V}
        k=sum(ind[x]==0 for x in I)
        a=sum(any((x,v) in E for v in N[x]-{par[x]}) for x in V)
        e=sum(max(0,ind[x]-1) for x in V-I)
        yield dict(key=f'{d}-{p}-{int(rev)}-{r}',n=n,d=d,p=p,q=q,k=k,E=e,a=a,deficit=k+2*e-a,
            result='passes' if k+2*e<=a else 'insufficient',dense=(d==1),locked=(d<=2*q or (d>=10 and d-1<=2*q)))
if __name__=='__main__':
    for d,p in [(1,4),(3,4),(14,12),(15,12),(30,30)]:
        for row in case(d,p,7):
            print(json.dumps(row))
