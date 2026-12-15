"""I28. The numerical path test cannot prescribe two consecutive high positions."""
import json
from itertools import permutations

def witness():
    n,k=12,7
    H=set(range(6))
    G=[set() for i in range(n)]
    def edge(i,j):
        G[i].add(j)
        G[j].add(i)
    for x in (6,7):
        edge(0,x)
    for i in range(1,6):
        edge(0,i)
        for y in range(6,12):
            edge(i,y)
    assert H=={x for x in range(n) if len(G[x])>=k}
    for mask in range(1,(1<<n)-1):
        S={x for x in range(n) if mask>>x&1}
        assert len(S)<2*len(H&S.union(*(G[i] for i in S)))
    R=len(G[0]&H)
    D=min(len(G[i]-{0}) for i in H-{0})
    assert (D-3)*((R+1)//2)>1
    paths=[[0,*v] for v in permutations(range(1,n),4)
           if all(y in G[x] for x,y in zip((0,*v),v))]
    assert paths and not any(p[1] in H and p[2] in H for p in paths)
    return dict(n=n,k=k,root=0,H=sorted(H),neighbors=list(map(sorted,G)),R=R,D=D,
                path_count=len(paths),extension=paths[0],sets=(1<<n)-2)
if __name__=='__main__':
    print(json.dumps(witness()))
