"""Independent small checks of the 19-extremum and the failure of matching."""
from lifts import P,Q,branches
def maximum_matching(edges):
    adj={}
    for u,v in edges: adj.setdefault(u,set()).add(v)
    owner={}
    def augment(u,seen):
        for v in adj[u]-seen:
            if v in seen:continue
            seen.add(v)
            if v not in owner or augment(owner[v],seen):
                owner[v]=u
                return True
        return False
    return sum(augment(u,set()) for u in adj)

if __name__=='__main__':
    n,a,b=6639326,8152511,8153291
    assert branches(n,a,P*Q)==[0] and branches(n,b,P*Q)==[2]
    assert not any(branches(n,x,P*Q) for x in range(a+1,b))
    old=[x for x in range(a,b+1) if branches(n,x,P)]
    print('old bounding-survivor distances inside sharp gap:',[y-x for x,y in zip(old,old[1:])])
    n,a=20789,485321
    edges=[(x%Q,(x+6*j)%Q) for x in range(a+1,a+786) for j in branches(n,x,P)]
    kept=[sum(u not in (left,(left-6)%Q) and v not in (right,(right+12)%Q) for u,v in edges)
          for left in range(Q) for right in range(Q)]
    print('785-window: edges, matching size, minimum surviving edges:',len(edges),maximum_matching(edges),min(kept))
    assert maximum_matching(edges)<5 and min(kept)>0
