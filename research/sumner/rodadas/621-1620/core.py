"""Canonical numerical cores for cut 25, up to three sinks."""
import csv
import sys
from pathlib import Path
from functools import lru_cache
from itertools import combinations_with_replacement, combinations
from collections import Counter
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'111-140'))
from pools140 import partitions, costs, classify_profile

@lru_cache(None)
def loss(cost,ports):
    masks=[set(v) for v in combinations(range(7),cost)]
    targets=list(combinations(range(7),ports))
    return max(sum(any((a*x+b)%7 in mask for x in target)
                   for a in (1,2,4) for b in range(7))
               for mask in masks for target in targets)

def extra_color(profile,w,d):
    if not 1<=d<=3:return False
    for idx in combinations_with_replacement(range(len(w)),d):
        if any(idx.count(i)>w[i] for i in idx):continue
        degrees=[profile[i][1] for i in idx]
        if sum(degrees)+3-d<=5:return True
        if d==3 and len(set(idx))==2 and sum(profile[i][1] for i in set(idx))<=4:return True
    return False

def classify(profile,t,c):
    N=2*sum(s for s,l in profile)+5
    w=[max(1,2*s-2) for s,l in profile]
    W=sum(w)
    method=classify_profile(profile,t,c)
    if method!='open':return method
    lo=N-t+1
    if lo>W:return 'zero'
    bound=21*min(lo*(N+1-lo),W*(N+1-W))
    bad=sum(v*sum(h*loss(k,l) for k,h in enumerate(c,1)) for v,(_,l) in zip(w,profile))
    if bad<bound:return 'affine'
    if sum(c[:2])>=5 and extra_color(profile,w,t+W-N):return 'colors'
    # Reserve the other (single-port) pools first. Move the anchor to a
    # position with W candidates, or avoid the two most omitted colours.
    for i,(_,l) in enumerate(profile):
        if any(j!=i and degree!=1 for j,(_,degree) in enumerate(profile)):continue
        if sum(degree for _,degree in profile)>5:continue
        r=W-w[i]
        # If zmax>N-r, at most rest omissions are outside that column.
        rest=max(0,25-(N-r+1))
        if rest-(rest+5)//6>N-W:continue
        blocked=sum(h*loss(k,l) for k,h in enumerate(c,1))
        if 21*N-blocked>21*(W-1):return 'wide_anchor'
    return 'open'

def enumerate_cores():
    for t in range(12,26):
        # q>=t-5 implies L>=5+q>=t.
        for q in range(2,t-5):
            for s in range(q+1):
                if 5+2*q-s>=t:continue
                m=max(3,(t-4)//2,2*q-s)
                for sizes in partitions(m,q):
                    if sizes.count(1)!=s:continue
                    profiles=set()
                    for a,b in combinations_with_replacement(range(q+1),2):
                        profiles.add(tuple(sorted((v,1+int(i==a)+int(i==b)) for i,v in enumerate(sizes))))
                    for profile in sorted(profiles):
                        for c in costs(t):
                            yield t,m+7,profile,c,classify(profile,t,c)
if __name__=='__main__':
    data=list(enumerate_cores())
    assert len(data)>=1000
    with (root/'results.tsv').open('w') as out,(root/'residuals.tsv').open('w') as rem:
        print('round\tfirst_core\tlast_core\tt_min\tt_max\tprofiles\topen',file=out)
        print('index\tt\tn\t(size,ports)\tcost_counts',file=rem)
        for j in range(1000):
            start=len(data)*j//1000;end=len(data)*(j+1)//1000
            batch=data[start:end]
            assert batch
            print(621+j,start+1,end,batch[0][0],batch[-1][0],len(batch),sum(x[-1]=='open' for x in batch),sep='\t',file=out)
            for i,(t,n,p,c,z) in enumerate(batch,start+1):
                if z=='open':print(i,t,n,p,c,sep='\t',file=rem)
    for t in range(12,26):
        vals=[x for x in data if x[0]==t]
        print(t,len(vals),sum(x[-1]=='open' for x in vals))
