"""Exhaust the local r=4, b=1 pivot test, NOT an enumeration of host graphs."""
from itertools import combinations
V=range(6)
pairs=list(combinations(V,2))
# With only r+1 candidates the regular tournament on five defeats this test.
assert all(sum((z-y)%5 in (1,2) for z in range(5))==2 for y in range(5))
for mask in range(1<<15):
    adj=[set() for _ in V]
    for n,(u,v) in enumerate(pairs):
        if mask>>n&1:u,v=v,u
        adj[u].add(v)
    y=min(V,key=lambda v:len(adj[v]))
    omit=min(adj[y] or (set(V)-{y}))
    P=sorted(set(V)-{omit,y})
    assert len(adj[y].intersection(P))<=1
    worst=max(min(sum(z in adj[u] for u in U)+(z in adj[y]) for z in U)
              for k in range(1,5) for U in combinations(P,k))
    assert worst<=1
    print(mask,y,omit,*P,worst)
