from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'R24305'))
from cores import forks,reroot,dp,old,piece,cache
from collections import Counter
from itertools import product
from random import Random
@cache
def size(x):
    return 1+sum(size(y) for _,y in x)

def excess(groups):
    mass=extra=0
    for j in sorted(groups):
        extra=max(extra,j-2-mass)
        mass+=j
    return extra

@cache
def fringe(x,s):
    ans=[]
    for a,y in x:
        if a!=s:ans.append(size(y))
        else:ans.extend(fringe(y,s))
    return tuple(ans)

@cache
def price(x,s,sharp):
    a,e=piece(x,-s)
    if sharp and len(x)==2 and all(d==s for d,_ in x):
        qs=[sum(c==s for c,_ in y) for d,y in x]
        if qs[0]==qs[1] and qs[0]>=(9 if sharp==1 else 7 if sharp==2 else 1) and all(not z for _,y in x for c,z in y if c==s):
            if sharp==3:
                q=qs[0]
                return next((s for s in range(2*q+5,a+e) if (s-2)*(s-1-2*q)>(2*q+1)*(q+1)),a+e)
            return min(a+e,4*qs[0] if sharp==1 else (10*qs[0]+8)//3)
    return a+e

def cut(x,n,sharp):
    b=size(x)
    if b<3:return False
    if sum(price(x,s,sharp) for s in (-1,1))>b:return False
    for s in (-1,1):
        arms=[size(y) for a,y in x if a==s]
        u=sum(arms)+excess(arms)
        v=b-1+excess(fringe(x,s))
        if u and u+v>n+b-2:return False
    return True

def pieces(x):
    # one orientation of a cut, the side away from the reference root
    for _,y in x:
        yield y
        yield from pieces(y)

def trial(r,arms,allroots=False):
    x=forks(r,arms)
    n=size(x)
    h=[cut(y,n,False) for y in pieces(x)]
    k=[cut(y,n,2) for y in pieces(x)]
    assert len(h)==n-1 and all(not a or b for a,b in zip(h,k))
    base=old(r,arms)
    score=max(v+j for j,v in dp(x).items())
    result=[n,base,score,sum(h),sum(k),sum(cut(y,n,1) for y in pieces(x))]
    if allroots:
        full=max(v+j for s,i,y in reroot(x) for j,v in dp(y).items())
        reverse=[cut(y,n,2) for s,i,w in reroot(x) if s==1 for _,y in w]
        assert len(reverse)==2*(n-1)
        result.extend([full,sum(reverse)])
    return result

if __name__=='__main__':
    counts=Counter()
    for q in range(9,31):
        for p in (q-2,q-1,q):
            arms=[(8,0,[(p,q)]*2)]*2+[(9,0,[(1,2)]*2),(1,0,[(4,30)]*2)]
            res=trial(0,arms,q==13 and p==12)
            print(json.dumps(['width',p,q,res,str(bool(res[4]))]))
            counts['width',bool(res[4])]+=1
    # All terminal outward leaf counts are at least five.
    for p,q,d,k in product(range(6,14),range(9,16),(9,12,15,20),(2,3,4)):
        arms=[(d,0,[(p,q)]*2)]*k+[(23,0,[(3,5)]*2),(1,0,[(4,30)]*2)]
        res=trial(0,arms)
        label=('old' if res[1] or res[2]>=0 else 'cut' if res[3] else '4q' if res[5] else 'stars' if res[4] else 'miss')
        print(json.dumps(['mixed',p,q,d,k,res,label]))
        counts['mixed',label]+=1
    for q,p,d,k in product(range(12,25),range(6,16),(8,12,16),(3,5)):
        arms=[(d,0,[(p,q)]*2)]*k+[(23,0,[(3,5)]*2),(1,0,[(4,30)]*2)]
        res=trial(0,arms)
        short=forks(0,[(1,0,[(p,q-1)]*2)])[0][1]
        pin=cut(short,res[0]-3,2)
        label='prior' if res[1] or res[2]>=0 or res[4] else 'pivot' if pin else 'miss'
        w=sum(cut(y,res[0],3) for y in pieces(forks(0,arms)))
        wp=cut(short,res[0]-3,3)
        new='prior' if res[1] or res[2]>=0 else 'weighted' if w else 'weighted_pin' if wp else 'miss'
        counts['weighted',new]+=1
        print(json.dumps(['pin',p,q,d,k,res,pin,label,w,wp,new]))
        counts['pin',label]+=1
    for q in range(12,101):
        arms=[(8,0,[(9,q)]*2)]*5+[(23,0,[(1,5)]*2),(1,0,[(4,30)]*2)]
        res=trial(0,arms)
        short=forks(0,[(1,0,[(9,q-1)]*2)])[0][1]
        w=sum(cut(y,res[0],3) for y in pieces(forks(0,arms)))
        wp=cut(short,res[0]-3,3)
        label='prior' if res[1] or res[2]>=0 else 'weighted' if w else 'weighted_pin' if wp else 'miss'
        counts['boundary',label]+=1
        if q in (25,26,40):
            x=forks(0,arms)
            full=max(v+j for s,i,y in reroot(x) for j,v in dp(y).items())
            sides=[cut(y,size(x),3) for s,i,w in reroot(x) if s==1 for _,y in w]
            assert len(sides)==2*(size(x)-1) and full==-6 and not any(sides)
            res.extend([full,len(sides),sum(sides)])
        print(json.dumps(['boundary',9,q,res,w,wp,label]))
    print(counts,file=sys.stderr)
