"""Tree-side tests only. No host or non-embedding is asserted."""
from itertools import combinations
import json
def check(mixed):
    n=37
    V=set(range(n))
    arcs=set()
    for i in range(3):
        p=[0]+list(range(4*i+1,4*i+5))
        for u,v in zip(p,p[1:]):
            arcs.add((u,v) if i==2 else (v,u))
        for j in range(8):
            v=13+i*8+j
            arcs.add((v,p[-1]) if mixed and j==0 and i==0 else (p[-1],v))
    out={x:{v for u,v in arcs if u==x} for x in V}
    inc={x:{u for u,v in arcs if v==x} for x in V}
    N={u:out[u]|inc[u] for u in V}
    def comp(x,U):
        found={x}
        while True:
            new=found|((set.union(*(N[y] for y in found)))&U)
            if new==found: return found
            found=new
    assert len(arcs)==n-1 and comp(0,V)==V
    leaves={v for v in V if len(N[v])==1}
    sinks={v for v in V if not out[v]}
    assert sinks<=leaves and len(leaves)>4 and 3*len(leaves)>=n+4 and n-len(leaves)>=5
    def heart(H):
        rest=V-H
        while rest:
            S=comp(min(rest),rest)
            if not (all(len(out[x])==1 for x in S) or all(len(inc[x])==1 for x in S)):
                return False
            rest-=S
        return True
    connected=0
    for H in combinations(range(n),4):
        if comp(H[0],set(H))==set(H):
            connected+=1
            assert not heart(set(H))
    candidates=[]
    for r in V:
        land=[x for x in inc[r] if comp(x,V-{r}) & sinks]
        assert not (len(land)>=2 and out[r]&sinks)
        for x in land:
            for z in out[r]:
                A,B=comp(x,V-{r}),comp(z,V-{r})
                if not (B & sinks - {z}) or not (sinks-A-B): continue
                budget=sum(max(1,2*len(U)-4) for U in [A,B])
                assert budget>n
                candidates.append([r,x,z,budget])
    return dict(key='mixed' if mixed else 'pure',arcs=sorted(arcs),connected=connected,n=n,leaves=len(leaves),sinks=len(sinks),cuts=candidates,result='no four-heart, no merge_cut, no two_sides')
if __name__=='__main__':
    for sign in [False,True]:
        print(json.dumps(check(sign)))
