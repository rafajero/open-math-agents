"""Maximum number of bases with pairwise disjoint supports, at most one support per base."""
from functools import lru_cache
from itertools import product
import json
from scan import ROOT,mask,prime,passes
def minimal(sets):
    return sorted((a for a in sets if not any(b<a for b in sets)),key=lambda a:tuple(sorted(a)))
def pack(groups):
    xs=list(groups);ps=sorted(set().union(*(z for opts in groups.values() for z in opts)))
    code=lambda z:sum(1<<ps.index(p) for p in z)
    opts=[[code(z) for z in groups[x]] for x in xs]
    suffix=[0]*(len(xs)+1)
    for i in reversed(range(len(xs))):
        suffix[i]=suffix[i+1]
        for z in opts[i]:suffix[i]|=z
    @lru_cache(None)
    def best(i,used):
        if i==len(xs):return ()
        skip=best(i+1,used&suffix[i+1]);ans=skip
        for j,z in enumerate(opts[i]):
            if z&used:continue
            nxt=((xs[i],groups[xs[i]][j]),)+best(i+1,(used|z)&suffix[i+1])
            if len(nxt)>len(ans):ans=nxt
        return ans
    return [[x,sorted(z)] for x,z in best(0,0)]
def study(n):
    groups={};full={};direct={}
    for x in range(2,n-17):
        y=2*n-18-x;u=int(mask[x]);v=int(mask[y])
        if not passes(u,v):continue
        marks=lambda a,b:frozenset(z+6*i for z,m in [(x,a),(y,b)] for i in range(4) if m>>i&1)
        S=marks(u,v);full[x]=[S]
        groups[x]=minimal({marks(a,b) for a,b in product(range(16),repeat=2) if a&u==a and b&v==b and passes(a,b)})
        direct[x]=minimal({frozenset((p,2*n-p,h,k)) for p in S if 2*n-p in S for h in S if abs(p-h) in (6,12) for k in S if abs(2*n-p-k) in (6,12)})
    out={}
    for key,g in [('all_window_primes',full),('minimal_profile',groups),('partition',direct)]:
        witness=pack(g);assert len(frozenset().union(*(set(z) for x,z in witness)))==sum(len(z) for x,z in witness)
        out[key]={'options':{x:[sorted(z) for z in opts] for x,opts in g.items()},'max_packing':witness}
        print(n,key,len(g),len(witness))
    return out
if __name__=='__main__':(ROOT/'packings.json').write_text(json.dumps({n:study(n) for n in (2014,2284)},indent=1))
