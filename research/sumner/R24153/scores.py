"""Refine the host split by all degree histograms allowed by semidegree
and by the tournament degree sum. Connected seeds are paths, stars, or
arbitrary subtrees via the 3k-3 bound. Check only residual configurations.
"""
from functools import lru_cache
from collections import Counter
from paths import checks
import itertools,json

@lru_cache(None)
def histograms(n):
    N=2*n-2
    def build(i,vertices,weight):
        if i==7:
            if weight==7*vertices:yield (vertices,)
            return
        for h in range(vertices+1):
            left=vertices-h;w=weight-i*h
            if (i+1)*left<=w<=7*left:
                for rest in build(i+1,left,w):yield (h,)+rest
    return list(build(0,N,7*(n-1)))
@lru_cache(None)
def seeds(m,arcs):
    res=[]
    for mask in range(1,1<<m):
        verts=tuple(i for i in range(m) if mask>>i&1); s=len(verts)
        E=[(x,y) for x,y in arcs if x in verts and y in verts]
        if len(E)!=s-1:continue
        deg=Counter(x for edge in E for x in edge)
        need=max(s,3*s-3)
        if max(deg.values(),default=0)<=2:need=min(need,6)
        if max(deg.values(),default=0)==s-1:need=min(need,max(s,2*(s-1)))
        res.append((verts,need))
    return res
@lru_cache(None)
def counts(n,b,t,need):
    flags=bytearray((len(histograms(n))+7)//8)
    for i,h in enumerate(histograms(n)):
        cnt=sum((h if b else h[::-1])[t-1:])
        if cnt>=need: flags[i//8]|=1<<(i%8)
    return int.from_bytes(flags,'little')

@lru_cache(None)
def boundary(n):
    return sum(1<<i for i,h in enumerate(histograms(n)) if h[0] or h[7])

def solve(n,arcs,k):
    H=histograms(n);allbits=(1<<len(H))-1;covered=0
    cert=[]
    for b in range(2):
        for t in range(2,6):
            for v,need in sorted(seeds(n-5,arcs),key=lambda e:e[1]):
                hit=counts(n,b,t,need)
                if hit & ~covered and not checks(k,arcs,v,b,t):
                    cert.append([b,t,v,need]);covered |= hit;break
    miss=allbits^covered
    # The compiled strong-semidegree theorem covers histograms with
    # neither signed degree attaining n-5.
    exact=boundary(n)
    miss &= exact
    ex=H[(miss&-miss).bit_length()-1] if miss else None
    return cert,miss.bit_count(),ex
if __name__=='__main__':
    tally=Counter()
    with open('scores.jsonl','w') as out:
        for line in open('paths.jsonl'):
            n,arcs,k,r=json.loads(line)
            if not any(a[-1] for a in r):continue
            c,num,ex=solve(n,tuple(map(tuple,arcs)),tuple(k))
            out.write(json.dumps([n,arcs,k,c,num,ex],separators=(',',':'))+'\n')
            tally[n,bool(num)]+=1
    print(tally, {n:len(histograms(n)) for n in (10,11)})
