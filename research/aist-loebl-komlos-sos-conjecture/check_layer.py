"""Exact finite checks for Spider.md. Python 3, standard library."""
import argparse, json

def check(d,s,dense):
    a=5*d-1
    g=a-d
    k=2*a-1
    p=d+1
    lens=[1 if s else 3]+[4]*(d-1+s)+[2]*(g-d-s)
    assert sum(lens)==k and len(lens)==g
    assert g>=p-1 and 3*sum(x-1 for x in lens if x>2)+d<=k+3
    h=4*a
    H=set(range(h))
    L=set(range(h,2*h))
    t=k-p+1 if dense else a-1
    G=[set() for _ in range(2*h)]
    def edge(x,y):
        assert x!=y and y not in G[x]
        G[x].add(y)
        G[y].add(x)
    for x in range(h):
        for j in range(1,t//2+1):
            edge(x,(x+j)%h)
        if t%2 and x<h//2:
            edge(x,x+h//2)
        for j in range(k-t):
            edge(x,h+(x+j)%h)
    # Preserve the high degree while introducing two exceptional rows.
    for x in (0,h//2-1):
        y=h+(x+k-t-1)%h
        G[x].remove(y)
        G[y].remove(x)
    edge(0,h//2-1)
    assert {x for x in range(2*h) if len(G[x])>=k}==H
    assert (min(len(G[x]&L) for x in H)<p)==dense
    T=[]
    v=1
    for length in lens:
        T.append([0]+list(range(v,v+length)))
        v+=length
    f={0:0}
    leaves=[]
    def put(i,x):
        assert i not in f and x not in f.values()
        f[i]=x
    if dense:
        for path in sorted(T,key=len,reverse=True):
            i=0
            while len(path)-i>=3:
                x=f[path[i]]
                fresh=H-set(f.values())
                pairs=[(y,z) for y in G[x]&L-set(f.values()) for z in G[y]&fresh]
                if len(path)>=4 and pairs:
                    y,z=min(pairs)
                    put(path[i+1],y)
                    put(path[i+2],z)
                    i+=2
                else:
                    put(path[i+1],min(G[x]&fresh))
                    i+=1
            if i+1<len(path):
                leaves.append(path[-2:])
    else:
        for path in T:
            for i in range(0,len(path)-3,2):
                y=min(z for z in G[f[path[i]]]&L if z-h not in f.values())
                put(path[i+1],y)
                put(path[i+2],y-h)
            if len(path)%2==0:
                leaves.append(path[-2:])
        assert len(set(f.values())&H)==p
        for j,path in enumerate(T):
            if len(path)%2==0:
                continue
            x=f[path[-3]]
            usable=G[x]&H-set(f.values())
            if j%2 and usable:
                put(path[-2],min(usable))
                leaves.append(path[-2:])
            else:
                y=min(z for z in G[x]&L if z-h not in f.values())
                put(path[-2],y)
                put(path[-1],y-h)
    for i,j in leaves:
        assert f[i] in H
        put(j,min(G[f[i]]-set(f.values())))
    edges=[(x,y) for path in T for x,y in zip(path,path[1:])]
    assert len(set(f.values()))==k+1 and all(f[y] in G[f[x]] for x,y in edges)
    assert 1+sum(x//2 for x in lens)==a and k+1-g==a+d
    return dict(kind='layer',d=d,s=s,dense=dense,a=a,b=a,m=a+d,k=k,n=2*h,
                p=p,T=edges,f=[f[i] for i in range(k+1)])

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--jsonl')
    args=parser.parse_args()
    records=[check(d,s,t) for d in range(3,15) for s in (0,1) for t in (False,True)]
    if args.jsonl:
        with open(args.jsonl,'w') as out:
            for rec in records:
                print(json.dumps(rec),file=out)
    print(len(records),'injections,',sum(r['d']==3 for r in records),'at m=b+3')
