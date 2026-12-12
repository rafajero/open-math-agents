"""Test the root inequality in both directions, not non-embedding."""
import json
from itertools import product
n=61
arcs=set()
for i in range(1,6):
    j=6+11*(i-1)
    arcs.add((0,i))
    arcs.update((i,x) for x in range(j,j+7))
    arcs.update((x,i) for x in range(j+7,j+11))
V=set(range(n))
N={x:{v for u,v in arcs if u==x}|{u for u,v in arcs if v==x} for x in V}
assert len(arcs)==n-1 and sum(len(N[x])==1 for x in V)==55
assert all(sum(a==x for a,b in arcs)>1 and sum(b==x for a,b in arcs)>1 for x in range(1,6))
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
    d={x:sum((v,x) in E for v in N[x]-{par[x]}) for x in V}
    k=sum(d[x]==0 for x in I)
    a=sum(any((x,v) in E for v in N[x]-{par[x]}) for x in V)
    e=sum(max(0,d[x]-1) for x in V-I)
    assert k+2*e>a
    print(json.dumps(dict(key=f'{int(rev)}-{r}',k=k,E=e,a=a,deficit=k+2*e-a,result='insufficient')))
