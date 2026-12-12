"""Rooted oriented tree: tuple of (sign, subtree), +1 points away from root."""
from functools import lru_cache
from itertools import product
from random import Random
from collections import Counter
import json,sys
cache=lru_cache(maxsize=10000)

@cache
def piece(x,s):
    sub=[piece(y,s) for a,y in x if a==-s]
    return (1+sum(m for m,e in sub),sum(e+1 for m,e in sub)-1 if sub else 0)

def group(ys,s):
    if not ys: return 0
    mass=extra=0
    for m,e in sorted((piece(y,s) for y in ys),key=lambda z:z[1]):
        extra=max(extra,e-mass)
        mass+=m
    return 1-2*extra

@cache
def body(x,s):
    return group([y for a,y in x if a==s],s)+sum(body(y,s) for a,y in x)

def put(tab,key,val):
    if key not in tab or val>tab[key]: tab[key]=val

@cache
def dp(x):
    neg=[y for a,y in x if a<0]
    base=group(neg,-1)+sum(body(y,-1) for y in neg)-1
    tab={(0,0,False,0):base}
    for y in sorted((y for a,y in x if a>0),key=lambda y:piece(y,1)[1]):
        m,e=piece(y,1)
        nxt={}
        for (mass,extra,branch,par),v in tab.items():
            put(nxt,(mass+m,max(extra,e-mass),branch,par),v+body(y,1))
            for j,w in dp(y).items():
                put(nxt,(mass,extra,True,par^j),v+w)
        tab=nxt
    ans={}
    for (mass,extra,branch,par),v in tab.items():
        put(ans,par^(not branch),v+(mass>0)-2*extra-(not branch))
    return ans

def accepted(x):
    return any(v+1>=1-j for j,v in dp(x).items())

# Direct enumeration: no state merging, no use of body, piece, group or dp.
def brute(x):
    children=[]
    def visit(x):
        i=len(children)
        children.append([])
        for a,y in x:
            j=visit(y)
            children[i].append((a,j))
        return i
    visit(x)
    def block(i,s):
        parts=[block(j,s) for a,j in children[i] if a!=s]
        return 1+sum(m for m,l in parts),sum(l for m,l in parts) or 1
    def cost(ids,s):
        if not ids:return 0
        parts=sorted([block(i,s) for i in ids],key=lambda z:-z[1])
        slack=max([0]+[l-1-sum(m2 for m2,l2 in parts[k+1:]) for k,(m,l) in enumerate(parts)])
        return 1-2*slack
    ans={}
    for mask in range(1,1<<len(children),2):
        side=[0]*len(children)
        score=tips=0
        for i,ch in enumerate(children):
            inside=mask>>i&1
            if inside and side[i]:break
            if inside:
                core=[(a,j) for a,j in ch if mask>>j&1]
                if any(a<0 for a,j in core):break
                tips+=not core
                score-=1
                for a,j in ch:
                    if not mask>>j&1:side[j]=a
                for s in (-1,1):
                    score+=cost([j for a,j in ch if side[j]==s],s)
            else:
                for a,j in ch:side[j]=side[i]
                score+=cost([j for a,j in ch if a==side[i]],side[i])
        else:
            put(ans,tips%2,score-tips)
    return ans

def small(n):
    pool=[]
    for size in range(1,n+1):
        def gen(rem,j):
            if rem==0:yield ();return
            for k in range(j,len(pool)):
                m,a,y=pool[k]
                if m>rem:break
                for tail in gen(rem-m,k):yield ((a,y),)+tail
        layer=list(gen(size-1,0))
        for x in layer:
            yield size,x
            for a in (1,-1):pool.append((size,a,x))

def forks(r,arms):
    root=[(-1,((-1,()),(1,())))]*r
    for d,h,pairs in arms:
        u=tuple([(1,())]*h+[(1,tuple([(-1,())]*p+[(1,())]*q)) for p,q in pairs])
        for _ in range(d-1):u=((1,u),)
        root.append((1,u))
    return tuple(root)

def old(r,arms):
    rows=[(d+len(z),sum(p for p,q in z),h+sum(q for p,q in z),len(z)) for d,h,z in arms]
    return (all(q<=2*p for d,p,q,t in rows) or sum(max(0,d-2*q) for d,p,q,t in rows)<=(r+1 if r else 0)
            or sum(2*(p-t)-d for d,p,q,t in rows)<=0)

if __name__=='__main__':
    stats=Counter()
    for n,x in small(8):
        if n<2:continue
        assert dp(x)==brute(x),(x,dp(x),brute(x))
        stats[n]+=1
        print(json.dumps(['small',n,x,dp(x),'ok'],separators=(',',':')))
    print(stats,file=sys.stderr)
    rng=Random(24305)
    c=Counter()
    for i in range(3001):
        if i==0:
            r=2;arms=[(1,0,[(10,1)]*2)]*2+[(30,4,[(1,1)]*2)]
        else:
            r=rng.randrange(4)
            arms=[(rng.randint(1,30),rng.randint(0,6),[(rng.randint(1,18),rng.randint(1,6)) for j in range(rng.randint(1,4))]) for _ in range(rng.randint(2,6))]
        x=forks(r,arms)
        label=('old' if old(r,arms) else 'new' if accepted(x) else 'open')
        if i==0:assert label=='new'
        c[label]+=1
        print(json.dumps(['fork',r,arms,dp(x),label],separators=(',',':')))
    print(c,file=sys.stderr)

def reroot(x):
    adj=[]
    def visit(node):
        i=len(adj);adj.append([])
        for a,y in node:
            j=visit(y);adj[i].append((a,j));adj[j].append((-a,i))
        return i
    visit(x)
    def from_root(i,parent,s):
        return tuple((s*a,from_root(j,i,s)) for a,j in adj[i] if j!=parent)
    for s in (1,-1):
        for i in range(len(adj)):
            yield s,i,from_root(i,-1,s)

if __name__=='__main__':
    counter=Counter()
    for p in range(6,17):
        arms=[(10,0,[(p,2)]*2)]*2+[(1,0,[(4,30)]*2)]
        n=1+sum(d+h+sum(1+x+y for x,y in z) for d,h,z in arms)
        s=2*p+6
        assert 2*4+4*2<s+4 and s+2*4+3*2<=n-s-1+5
        best=-10**8
        for sign,i,y in reroot(forks(0,arms)):
            w=max(v+j for j,v in dp(y).items())
            best=max(w,best)
            counter['reroot']+=1
            print(json.dumps(['stress',p,sign,i,w,'pass' if w>=0 else 'miss']))
        assert (best<0)==(p>=7)
        print(json.dumps(['fan',p,n,s,best,'IH']))
        counter['fan']+=1
    arms=[(8,0,[(12,12)]*2)]*2+[(9,0,[(1,2)]*2),(1,0,[(4,30)]*2)]
    assert not old(0,arms)
    best=-10**8
    for sign,i,y in reroot(forks(0,arms)):
        w=max(v+j for j,v in dp(y).items())
        best=max(best,w)
        counter['residual']+=1
        print(json.dumps(['residual',sign,i,w,'miss']))
    assert best==-6
    print(counter,file=sys.stderr)
    assert 50+2*24+3*2<=154+4 and 1+2+24+24-1==50
    print(json.dumps(['balanced',205,154,50,24,24,'IH']))
    arms=[(8,0,[(12,13)]*2)]*2+arms[2:]
    assert not old(0,arms)
    best=-10**8
    for sign,i,y in reroot(forks(0,arms)):
        w=max(v+j for j,v in dp(y).items())
        best=max(best,w)
        print(json.dumps(['unequal',sign,i,w,'miss']))
    assert best==-6
