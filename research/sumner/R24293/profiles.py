"""Exact structural diagnostics, counted with labels and multiplicity.
The state code of each link is an integer in [0,9]."""
from itertools import product
import json
def check(par,code):
    h=len(par)+1
    a=0;E=[];n=h
    for j,(p,t) in enumerate(zip(par,code),1):
        if t<2:
            a+=1
            E.append((p,j) if t else (j,p))
        else:
            path=[p,n,n+1,j];n+=2
            for i,(x,y) in enumerate(zip(path,path[1:])):
                E.append((x,y) if (t-2)>>i&1 else (y,x))
    adj=[[] for _ in range(n)]
    for x,y in E:adj[x].append((y,True));adj[y].append((x,False))
    best=10**6;count=0;intersection=False
    for r in range(n):
        if not all(b for _,b in adj[r]):continue
        u=[[] for _ in adj];d=[[] for _ in adj];q=[(r,-1)]
        for x,p in q:
            for y,b in adj[x]:
                if y==p:continue
                (u if b else d)[x].append(y);q.append((y,x))
        down=sum(y<h for x in range(h) for y in d[x])
        active=h+sum(bool(x) for x in u[h:])
        short=links=0;adjbranch=False
        for v in range(n):
            if len(d[v])<2:continue
            pay=False
            for x in d[v]:
                l=1
                while len(d[x])==1:x=d[x][0];l+=1
                if not d[x]:short+=l<=2
                else:
                    adjbranch|=l==1
                    pay|=l==2
            links+=pay
        delta=2*(short+links)-active
        count+=1
        if not down:intersection=True
        if 2*down<=a and not adjbranch:assert delta<0
        # Use R24289 exact ordinary cost as a separate alternative.
        ordinary=2*sum(max(0,len(x)-1) for x in d)-active
        best=min(best,ordinary)
        if not adjbranch:best=min(best,delta)
    assert count and (a!=1 or intersection)
    assert not intersection or best<0
    return dict(key=''.join(map(str,par))+'-'+''.join(map(str,code)),h=h,a=a,best=best,common=intersection,
                result='adjacent' if a==h-1 else 'long' if not a else 'covered' if best<0 else 'residual')
for h in range(3,6):
    for par in product(*(range(j) for j in range(1,h))):
        for code in product(range(10),repeat=h-1):
            print(json.dumps(check(par,code)))
import random
r=random.Random(24293)
for i in range(12000):
    h=r.randint(6,24)
    par=[r.randrange(1 if i%4==0 else min(j,2) if i%4==1 else j) for j in range(1,h)]
    code=[r.randrange(2) if r.random()<.65 else r.randrange(2,10) for _ in par]
    if i%4==0:code=[0 if x<2 else x for x in code]
    x=check(par,code)
    x.update(key='sample-'+str(i),par=par,code=code)
    print(json.dumps(x))
