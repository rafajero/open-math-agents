"""Re-run from the round directory after the R24153 census. Standard Python."""
from collections import Counter, defaultdict
from functools import lru_cache as cached
from itertools import combinations
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'R24153'))
from scores import histograms,counts,boundary
cache=cached(None)

def neighbors(nodes,edges):
    graph={p:[] for p in nodes}
    for p,q in edges:
        graph[p].append((1,q));graph[q].append((0,p))
    return graph

def rooted(g,p,prev):
    return tuple(sorted((d,rooted(g,q,p)) for d,q in g[p] if q!=prev))

def forest(nodes,edges):
    g=neighbors(nodes,edges);left=set(nodes);trees=[]
    while left:
        comp={left.pop()};queue=list(comp)
        for p in queue:
            for _,q in g[p]:
                if q not in comp:comp.add(q);queue.append(q)
        left-=comp;trees.append(min(rooted(g,p,None) for p in comp))
    return tuple(sorted(trees))

def unpack(F):
    edges=[];nodes=[]
    def expand(tree):
        p=len(nodes);nodes.append(p)
        for d,child in tree:
            q=expand(child);edges.append((p,q) if d else (q,p))
        return p
    for tree in F:expand(tree)
    return nodes,edges

def sides(g,x):
    where={}
    def walk(p,prev,side):
        where[p]=side
        for _,q in g[p]:
            if q!=prev:walk(q,p,side)
    for d,q in g[x]:walk(q,x,d)
    return where

@cache
def forces_degree(size,good):
    # A tournament avoiding the good degrees must attain the prescribed arc sum.
    bad=[i for i in range(size) if not good>>i&1]
    possible=1
    for _ in range(size):
        value=0
        for d in bad:value|=possible<<d
        possible=value
    return not (possible>>(size*(size-1)//2)&1)

@cache
def bound(F):
    nodes,E=unpack(F);s=len(nodes)
    if s<=2:return s
    g=neighbors(nodes,E)
    cap=3*s-3  # connect the forest to an oriented tree and apply El Sahili.
    if max(len(g[p]) for p in nodes)<=2 and s<=6:cap=min(cap,4 if s<=4 else 6)
    if len(F)>1:
        for i,tree in enumerate(F):
            used=len(unpack((tree,))[0])
            cap=min(cap,max(bound((tree,)),used+bound(F[:i]+F[i+1:])))
    if len(F)==1 and max(map(len,g.values()))==s-1:cap=min(cap,2*s-2)
    if cap==s:return cap
    # Reserve a small set that supplies a single leaf in its required direction.
    for p in nodes:
        if len(g[p])!=1:continue
        small=bound(forest([v for v in nodes if v!=p],[(a,b) for a,b in E if p not in (a,b)]))
        for host in range(max(s,small),cap):
            left,need=host,0
            while left:need+=1;left=(left-1)//2
            if host-need>=small:cap=host;break
    if len(F)==1 and cap>s:
        pairs=set()
        for x in nodes:
            w=sides(g,x)
            pairs.add(tuple(bound(forest([v for v in w if w[v]==d],
                         [(a,b) for a,b in E if w.get(a)==w.get(b)==d])) for d in (0,1)))
        for host in range(s,cap):
            good=sum(1<<d for d in range(host) if any(a<=host-1-d and b<=d for a,b in pairs))
            if forces_degree(host,good):cap=host;break
    return cap

@cache
def support_classes(n):
    buckets=defaultdict(int)
    for i,h in enumerate(histograms(n)):
        if h[0] or h[-1]:
            support=sum(1<<j for j,c in enumerate(h) if c)
            buckets[support]|=1<<i
    return buckets

def prior(n,cert):
    miss=boundary(n)
    for b,t,v,need in cert:miss &= ~counts(n,b,t,need)
    return miss

def masks_for(key):
    return [(mask,{key[i] for i in range(5) if mask>>i&1},mask.bit_count()) for mask in range(1,32)]

def screen(n,E,k,cert,plant=True):
    m=n-5;N=2*n-2;core=list(range(m));g=neighbors(core,E)
    masks=masks_for(k)
    goal=Counter(k);op=sorted(goal.values())==[2,3] and len(set(a%2 for a in k))==2 and len({a//2 for a in k})==2
    if op and plant:return ['broom',[],[]]
    miss=prior(n,cert)
    supports=[s for s,h in support_classes(n).items() if h&miss]
    best=[None]*8
    for x in core:
        w=sides(g,x)
        core_count=[sum(a==b for a in w.values()) for b in (0,1)]
        opts=[]
        for extra in range(32 if plant else 1):
            if any(extra>>i&1 and k[i]//2==x for i in range(5)):continue
            es=list(E);colors=dict(w)
            for i,tag in enumerate(k):
                if extra>>i&1:
                    p=tag//2;j=m+i;colors[j]=w[p];es.append((p,j) if tag%2 else (j,p))
            needs=tuple(bound(forest([p for p in colors if colors[p]==b],
                              [(a,z) for a,z in es if colors.get(a)==colors.get(z)==b])) for b in (0,1))
            opts.append((extra,needs))
        for j in range(8):
            if best[j] is not None and not best[j][0]:continue
            d=m+j;host=[N-1-d,d]
            # Forced orientation on core pairs incident to the pivot.
            arcs=set(E)|{(x,p) if side else (p,x) for p,side in w.items()}
            base={z:(host[z%2]-core_count[z%2] if z//2==x else
                     1+sum((v,z//2) in arcs if z%2 else (z//2,v) in arcs for v in core)) for z in k}
            for mask,needs in opts:
                if any(a>b for a,b in zip(needs,host)):continue
                fail=[]
                for S,keys,count in masks:
                    if any((z^1) in keys for z in keys) or max(base[z] for z in keys)>=count:continue
                    if any(sum(z%2==b for z in keys)>2*(count-2)+1 for b in (0,1)):continue
                    total=0
                    for side in (0,1):
                        planted=sum(bool(mask>>i&1) and tag in keys and w[tag//2]==side for i,tag in enumerate(k))
                        total+=max(planted,host[side]-core_count[side] if 2*x+side in keys else 0)
                    if total<count:fail.append(S)
                individual=sum(len({k[i] for i in range(5) if S>>i&1})==1 for S in fail)
                rank=(bool(individual),len(fail),individual)
                if best[j] is None or rank<best[j][1]:best[j]=(fail,rank,x,mask)
                if not fail:break
    certified=sum(1<<j for j,v in enumerate(best) if v and not v[0])
    individual_ok=sum(1<<j for j,v in enumerate(best) if v and not v[1][0])
    # No branch placement possible at a degree is represented explicitly by null.
    left=[s for s in supports if not s&certified]
    status='split' if not left else ('union' if all(s&individual_ok for s in left) else 'individual')
    return [status,best,left]

def main():
    tally=Counter()
    with open('results.jsonl','w') as out:
        for line in open('../R24153/scores.jsonl'):
            n,E,k,cert,num,example=json.loads(line)
            if not num:continue
            result=screen(n,list(map(tuple,E)),k,cert)
            baseline=screen(n,list(map(tuple,E)),k,cert,False)
            result.append(baseline)
            tally[n,result[0],baseline[0]]+=1
            print(json.dumps([n,E,k,*result],separators=(',',':')),file=out)
        print(tally)
if __name__=='__main__':main()
