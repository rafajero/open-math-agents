"""Independent direct check. Embed every branch of a pivot with its leaves."""
from screen import bound,forest,neighbors,sides
from pathlib import Path
from collections import Counter
import json

def direct(n,E,k):
    m=n-5;E=list(map(tuple,E))
    for i,key in enumerate(k):
        p,b=divmod(key,2)
        E.append((p,m+i) if b else (m+i,p))
    nodes=range(n);g=neighbors(nodes,E)
    certificates=[]
    for x in range(m):
        w=sides(g,x)
        bounds=[bound(forest([q for q in w if w[q]==b],[(u,v) for u,v in E if w.get(u)==w.get(v)==b])) for b in (0,1)]
        certificates.append(bounds)
    # A tournament of order 2n-2 has a vertex of each of the types
    # outdegree at least n-1 and indegree at least n-1. Also use fixed arc sum.
    options=[next((x for x,(a,b) in enumerate(certificates) if a<=2*n-3-d and b<=d),None) for d in range(m,m+8)]
    bad=[d for d,x in enumerate(options,m) if x is None]
    possible=1
    for _ in range(2*n-2):
        nxt=0
        for d in bad:nxt|=possible<<d
        possible=nxt
    ok=not (possible>>((2*n-2)*(2*n-3)//2)&1)
    return [ok,certificates,options]

if __name__=='__main__':
    root=Path('../R24153')
    residual={(n,tuple(map(tuple,e)),tuple(k)) for n,e,k,_,count,_ in
              map(json.loads,(root/'scores.jsonl').open()) if count}
    tally=Counter()
    with open('all-degrees.jsonl','w') as all_out, open('direct.jsonl','w') as selected:
        for n,E,k,*_ in map(json.loads,(root/'configurations.jsonl').open()):
            r=direct(n,E,k)
            extreme=all(r[2][j] is not None for j in (0,7))
            high=all(x is not None for x in r[2][4:])
            assert extreme or high, (n,E,k)
            tally[n,'extremes' if extreme else 'high']+=1
            line=json.dumps([n,E,k,*r],separators=(',',':'))
            print(line,file=all_out)
            if (n,tuple(map(tuple,E)),tuple(k)) in residual:print(line,file=selected)
    print(tally)
