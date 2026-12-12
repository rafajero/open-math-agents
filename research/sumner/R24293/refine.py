"""Refine only mixed profiles missed by the first two sufficient criteria.
One sink leaf per center is counted, even if more are present."""
import json
from pathlib import Path
def check(row):
    h=row['h'];n=h;E=[]
    for j,(p,t) in enumerate(zip(row['par'],row['code']),1):
        if t<2:E.append((p,j) if t else (j,p))
        else:
            path=[p,n,n+1,j];n+=2
            for i,(x,y) in enumerate(zip(path,path[1:])):
                E.append((x,y) if (t-2)>>i&1 else (y,x))
    adj=[[] for _ in range(n)]
    for x,y in E:adj[x].append((y,1));adj[y].append((x,0))
    best=row['best'];base=best
    for root in range(n):
        if not all(b for _,b in adj[root]):continue
        up=[[] for _ in adj];down=[[] for _ in adj];queue=[(root,-1)]
        for v,p in queue:
            for x,b in adj[v]:
                if x!=p:
                    queue.append((x,v));(up if b else down)[v].append(x)
        def rec(v):
            B=K=g=S=f=m=eps=extra=0
            for u in down[v]:
                l=1
                while len(down[u])==1:u=down[u][0];l+=1
                if not down[u]:
                    f+=1;S+=l;m+=l<=2
                else:
                    t,e=rec(u);extra+=e
                    if l==1:B+=t+e
                    else:
                        K+=t+e+l-2;g+=1
                        if l==2:eps=1
            r=max(0,B+g+2*f-(K+S+m+eps+1))
            return 1+B+K+g+S-extra,extra+r+m+eps
        a=h+sum(bool(u) for u in up[h:])
        def piece(x):
            pre=0;stack=[x];t0=l0=0
            while stack:
                z=stack.pop();t0+=1;l0+=not down[z];stack.extend(down[z])
            while len(down[x])==1:x=down[x][0];pre+=1
            if not down[x]:return (0,t0)
            t,e=rec(x);assert t+pre==t0
            return min(e,l0-1),t0
        cost=0
        for v,U in enumerate(up):
            slots=sorted([piece(x) for x in U]+([(0,1)] if v<h else []))
            tail=spare=0
            for e,t in slots:
                spare=max(spare,e-tail);tail+=t
            cost+=spare
        best=min(best,2*cost-a)
    return dict(key=row['key'],before=base,after=best,result='recovered' if best<0 else 'residual')
for r in map(json.loads,open(Path(__file__).with_name('sample.jsonl'))):
    if r['result']=='residual':print(json.dumps(check(r)))
