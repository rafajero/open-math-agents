"""Extract a proof rule for each distinct branch bound used at the boundary."""
import json
from collections import Counter
from screen import bound,neighbors,forest,unpack,sides,forces_degree

def without(v,nodes,E):
    return forest([p for p in nodes if p!=v],[e for e in E if v not in e])

def branches(x,nodes,E):
    side=sides(neighbors(nodes,E),x)
    return [forest([v for v in side if side[v]==b],[(u,v) for u,v in E if side.get(u)==side.get(v)==b]) for b in (0,1)]

def peel(h):
    k=0
    while h:k+=1;h=(h-1)//2
    return k

def rule(F,limit):
    v,E=unpack(F);s=len(v);g=neighbors(v,E);mx=max(map(len,g.values()),default=0)
    if s<=2:return 'tiny',[],[]
    if mx<=2 and (s<=4 and limit>=4 or s<=6 and limit>=6):return 'path',[],[]
    if len(F)==1 and mx==s-1 and limit>=2*s-2:return 'star',[],[]
    if limit>=3*s-3:return 'el_sahili',[],[]
    if len(F)>1:
        for i,T in enumerate(F):
            child=[(T,),F[:i]+F[i+1:]]
            if bound(child[0])<=limit and len(unpack(child[0])[0])+bound(child[1])<=limit:return 'pack',[i],child
    for p in v:
        if len(g[p])==1:
            child=without(p,v,E)
            if bound(child)<=limit-peel(limit):return 'peel',[p],[child]
    assert len(F)==1
    options=[];children=[];pivots=[]
    for d in range(limit):
        for p in v:
            a,b=branches(p,v,E)
            if bound(a)<=limit-1-d and bound(b)<=d:
                options.append(d)
                if p not in pivots:pivots.append(p);children.extend([a,b])
                break
    assert forces_degree(limit,sum(1<<d for d in options))
    return 'degree',pivots,children

def main():
    ids={};rules=Counter()
    with open('bounds.jsonl','w') as bounds_out, open('pivots.jsonl','w') as pivots_out:
        def register(F):
            if F not in ids:
                limit=bound(F);name,args,children=rule(F,limit)
                deps=[register(child) for child in children]
                i=len(ids);ids[F]=i;rules[name]+=1
                print(json.dumps([i,F,limit,name,args,deps],separators=(',',':')),file=bounds_out)
            return ids[F]
        for n,E,k,_,pairs,opts in map(json.loads,open('all-degrees.jsonl')):
            m=n-5
            full=[tuple(e) for e in E]
            for i,tag in enumerate(k):
                p,b=divmod(tag,2);full.append((p,m+i) if b else (m+i,p))
            js=[0,7] if all(opts[j] is not None for j in (0,7)) else [4,5,6,7]
            branches_at={}
            for j in js:
                p=opts[j]
                if p not in branches_at:
                    fs=branches(p,range(n),full)
                    branches_at[p]=[register(F) for F in fs]
            print(json.dumps([n,E,k,[[j,opts[j],*branches_at[opts[j]]] for j in js]],separators=(',',':')),file=pivots_out)
    print(len(ids),rules)
if __name__=='__main__':main()
