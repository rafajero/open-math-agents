"""Apply the short-core criterion, testing both orientations of the core."""
import json
from pathlib import Path
here=Path(__file__).parent
def rows(file):return map(json.loads,open(here/(file+'.jsonl')))
bykey={x['key']:x for x in rows('sample')}
def margin(row):
    h=row['h'];n=h;E=[]
    for j,(p,t) in enumerate(zip(row['par'],row['code']),1):
        if t<2:E.append((p,j) if t else (j,p))
        else:
            path=[p,n,n+1,j];n+=2
            for i,(x,y) in enumerate(zip(path,path[1:])):
                E.append((x,y) if (t-2)>>i&1 else (y,x))
    adj=[[] for _ in range(n)]
    for x,y in E:adj[x].append((y,1));adj[y].append((x,0))
    best=100000
    for sign in (0,1):
        for r in range(n):
            if not all(f==sign for _,f in adj[r]):continue
            u=[[] for _ in adj];d=[[] for _ in adj];q=[(r,-1)]
            for v,p in q:
                for x,f in adj[v]:
                    if x!=p:
                        q.append((x,v));(u if f==sign else d)[v].append(x)
            a=sum(bool(x) for x in u)
            def part(x):
                order=1;leaves=0
                for y in d[x]:
                    size,tips=part(y);order+=size;leaves+=tips
                return order,leaves or 1
            total=0
            for B in u:
                tail=slack=0
                for e,t in sorted((l-1,s) for s,l in map(part,B)):
                    slack=max(slack,e-tail);tail+=t
                total+=slack
            best=min(best,n-h+2*total-a)
    return best
for x in rows('refined'):
    if x['result']=='residual':
        v=margin(bykey[x['key']])
        print(json.dumps(dict(key=x['key'],margin=v,result='core' if v<=0 else 'residual')))
