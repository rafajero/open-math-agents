"""Audit the weighted neighbourhood inequality. One row per tournament.
The suffix is of length at least two. Vertices have labels 0,...,n-1."""
import itertools,json,random
rng=random.Random(24294)
def check(n,mask,key):
    G=[0]*n
    for j,(a,b) in enumerate(itertools.combinations(range(n),2)):
        if mask>>j&1:a,b=b,a
        G[a]|=1<<b
    whole=(1<<n)-1
    def pick(tie):
        left=whole;p=[];changes=0
        for _ in range(n-2):
            scores=[((G[a]&left).bit_count(),a) for a in range(n) if left>>a&1]
            d=max(scores)[0];j=min(scores)[0]
            a=next(x for s,x in scores if s==d)
            if tie and p and d==j:
                b=next((x for s,x in scores if G[x]>>p[-1]&1),a)
                changes+=a!=b;a=b
            left^=1<<a;p.append(a)
        return p,changes
    def scan(p):
        u=0;best=100;three=100
        for r,x in enumerate(p,1):
            u|=1<<x
            # Any P of size at least two is allowed.
            a=u
            while a:
                t=a.bit_count()
                if t>=2:
                    w=0;v=a
                    while v:
                        j=v&-v;v-=j;w|=G[j.bit_length()-1]
                    w&=~a
                    gain=w.bit_count()+(w&~u).bit_count()-(n-r)
                    best=min(best,gain)
                    if t>=3:three=min(three,gain)
                a=(a-1)&u
        return best,three
    p,changes=pick(True);b,t=scan(p);assert b>=1
    old=scan(pick(False)[0])[0] if changes else b
    print(json.dumps(dict(key=key,n=n,mask=mask,changes=changes,old=old,bonus=b,triple=t if n>=5 else None,result='verified')))
for n in range(4,7):
    for m in range(1<<(n*(n-1)//2)):check(n,m,f'all-{n}-{m}')
for i in range(600):
    n=7+i%6;check(n,rng.getrandbits(n*(n-1)//2),f'sample-{i}')
