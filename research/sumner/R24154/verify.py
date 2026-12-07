"""Standalone verifier for the branch certificates, independent of the search code."""
import json
from collections import Counter
from itertools import zip_longest

def freeze(x):return tuple(map(freeze,x)) if isinstance(x,list) else x

def decode(shape):
    vertices=set();edges=set()
    def visit(T):
        v=len(vertices);vertices.add(v)
        for d,child in T:
            w=visit(child);edges.add((v,w) if d else (w,v))
        return v
    for T in shape:visit(T)
    return vertices,edges

def components(vertices,edges):
    left=set(vertices);parts=[]
    while left:
        group={next(iter(left))}
        while True:
            enlarged=group|{w for e in edges if group.intersection(e) for w in e}
            if group==enlarged:break
            group=enlarged
        parts.append(group);left-=group
    return parts

def canonical(vertices,edges):
    def rooted(x,prev):
        return tuple(sorted([(1,rooted(v,x)) for u,v in edges if u==x and v!=prev]+
                            [(0,rooted(u,x)) for u,v in edges if v==x and u!=prev]))
    return tuple(sorted(min(rooted(x,None) for x in group) for group in components(vertices,edges)))

def cut(vertices,edges,x):
    reduced={e for e in edges if x not in e}
    sides=[set(),set()]
    for group in components(vertices-{x},reduced):
        attach=[(int(a==x),a if b==x else b) for a,b in edges if x in (a,b) and group.intersection((a,b))]
        assert len(attach)==1
        sides[attach[0][0]]|=group
    return [canonical(side,{(a,b) for a,b in reduced if a in side and b in side}) for side in sides]

def check():
    db=[]
    for i,shape,h,rule,args,refs in map(json.loads,open('bounds.jsonl')):
        shape=freeze(shape);V,E=decode(shape);s=len(V);assert i==len(db) and h>=s
        assert all(0<=j<i for j in refs)
        deg={v:sum(v in e for e in E) for v in V}
        dependencies=[db[j] for j in refs]
        if rule=='tiny':assert s<=2 and not refs
        elif rule=='path':assert max(deg.values())<=2 and ((s<=4 and h>=4) or (s<=6 and h>=6)) and not refs
        elif rule=='star':assert len(shape)==1 and max(deg.values())==s-1 and h>=2*s-2 and not refs
        elif rule=='pack':
            j,=args;(A,a),(B,b)=dependencies
            assert A==(shape[j],) and B==shape[:j]+shape[j+1:]
            assert h>=a and h-len(decode(A)[0])>=b
        elif rule=='peel':
            x,=args;(T,t),=dependencies
            assert deg[x]==1 and T==canonical(V-{x},{e for e in E if x not in e})
            # With k greedily chosen vertices the undominated residue is
            # at most the result of k iterations of (v-1)//2.
            rem=h
            for _ in range(h-t):
                if rem:rem=(rem-1)//2
            assert rem==0
        elif rule=='degree':
            assert len(shape)==1 and len(refs)==2*len(args)
            admissible=set()
            for j,x in enumerate(args):
                (A,a),(B,b)=dependencies[2*j:2*j+2]
                assert [A,B]==cut(V,E,x)
                admissible.update(range(b,h-a))
            bad=set(range(h))-admissible;sums={0}
            for _ in range(h):sums={v+d for v in sums for d in bad}
            assert h*(h-1)//2 not in sums
        else:raise AssertionError(rule)
        db.append((shape,h))
    tally=Counter()
    for src,row in zip_longest(open('../R24153/configurations.jsonl'),open('pivots.jsonl')):
        assert src and row
        n,E,k,choices=json.loads(row)
        assert [n,E,k]==json.loads(src)[:3]
        m=n-5;V=set(range(n));edges=set(map(tuple,E))
        for j,tag in enumerate(k):
            p=tag//2
            edges.add((p,m+j) if tag%2 else (m+j,p))
        assert [a[0] for a in choices] in ([0,7],[4,5,6,7])
        for offset,x,l,r in choices:
            assert 0<=l<len(db) and 0<=r<len(db)
            (A,a),(B,b)=db[l],db[r]
            assert [A,B]==cut(V,edges,x)
            d=m+offset
            assert b<=d and a<=2*n-3-d
        tally[n,len(choices)]+=1
    assert sum(tally.values())==23057
    print('Verified',len(db),'distinct bounds and',dict(sorted(tally.items())))
if __name__=='__main__':check()
