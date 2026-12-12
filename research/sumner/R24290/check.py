"""Structural checks. Output one JSON record per oriented tree, not per tournament."""
import json,random,itertools
def check(key,E):
    n=len(E)+1
    adj=[[] for _ in range(n)]
    for x,y in E:
        adj[x].append((y,1));adj[y].append((x,0))
    k=sum(len(v)==1 for v in adj)
    gd=[];gu=[];dl=[];du=[]
    for root in range(n):
        queue=[(root,-1)]
        a=b=m=D=0
        for v,p in queue:
            down=up=0
            for w,f in adj[v]:
                if w==p:continue
                up+=f;down+=1-f
                queue.append((w,v))
            D+=down;a+=up>0;b+=down>0;m+=min(up,down)>0
        assert len(queue)==n
        U=n-1-D
        gd.append(2*D-b);gu.append(2*U-a)
        dl.append(2*(D-b)-a);du.append(2*(U-a)-b)
        assert gd[-1]+gu[-1]==n+k-2-(len(adj[root])==1)-m
        assert dl[-1]+du[-1]==3*k-n-2-3*(m+(len(adj[root])==1))
    for x,y in E:
        assert gd[x]<gd[y] and gu[y]<gu[x] and dl[x]<=dl[y] and du[y]<=du[x]
    gamma=min(gd+gu)-(n-k-1)
    delta=min(dl+du)
    assert gamma>0 or delta<0
    def compress(sign):
        vals=[]
        for root in range(n):
            if not all(f==sign for w,f in adj[root]):continue
            queue=[(root,-1)]; kids=[[] for _ in adj]; bloc=[[] for _ in adj]
            for v,p in queue:
                for w,f in adj[v]:
                    if w==p:continue
                    queue.append((w,v))
                    (kids if f==sign else bloc)[v].append(w)
            size=[1]*n;leaves=[0]*n;active=old=new=0
            for v,p in reversed(queue):
                size[v]+=sum(size[w] for w in bloc[v])
                leaves[v]=sum(leaves[w] for w in bloc[v]) or 1
                if not kids[v]: continue
                active+=1
                blocks=sorted(((leaves[w]-1,size[w]) for w in kids[v]),reverse=True)
                old+=sum(e for e,t in blocks)
                room=tail=0
                for e,t in reversed(blocks):
                    room=max(room,e-tail);tail+=t
                new+=room
                assert room<=sum(e for e,t in blocks)-(blocks[0][0]>0 and len(blocks)>1)
            assert 2*old-active==(dl if sign else du)[root]
            vals.append(2*new-active)
        return min(vals)
    z=min(compress(1),compress(0))
    assert z<=delta
    print(json.dumps(dict(key=key,n=n,k=k,old=delta,new=z,result='old' if delta<0 else 'gain' if z<0 else 'residual')))
    return gamma,delta
def hubs(h,f,r,shape,mode,seed):
    rng=random.Random(seed)
    E=[];t=h
    for i in range(h):
        for _ in range(f):
            E.append((i,t));t+=1
        if not i:continue
        p={'star':0,'chain':i-1,'random':rng.randrange(i)}[shape]
        path=[p]+list(range(t,t+r))+[i];t+=r
        for j,(v,w) in enumerate(zip(path,path[1:])):
            out={'in':False,'out':True,'alt':j%2==0,'random':rng.getrandbits(1)}[mode]
            E.append((v,w) if out else (w,v))
    return E
for h in (2,3,5,10,15,20):
    for shape,mode in itertools.product(('star','chain','random'),('in','out','alt','random')):
        for seed in range(8 if 'random' in (shape,mode) else 1):
            g,d=check(f'five-{h}-{shape}-{mode}-{seed}',hubs(h,5,9,shape,mode,seed))
            assert d<0
for h in range(3,23):
    for f in (5,6,7):
        for r in range(0,11):
            check(f'limit-{h}-{f}-{r}',hubs(h,f,r,'star','in',0))
for n in range(3,8):
    for p in itertools.product(*(range(i) for i in range(1,n))):
        for mask in range(1<<(n-1)):
            E=[(i,v) if mask>>(i-1)&1 else (v,i) for i,v in enumerate(p,1)]
            check('small-'+''.join(map(str,p))+'-'+str(mask),E)
