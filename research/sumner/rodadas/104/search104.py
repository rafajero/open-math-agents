"""Enumerate all forests with <=3 sinks lacking a terminal Paley7 copy."""
import sys
from pathlib import Path
from itertools import combinations
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'103'))
from forests103 import canon, classify

def features(n,es):
    out=[0]*n; inn=[0]*n; part=list(range(n))
    for x,y in es:
        out[x]+=1; inn[y]+=1
        i,j=part[x],part[y]
        part=[i if c==j else c for c in part]
    return out,inn,part

def delete(n,es,x):
    return tuple((a-(a>x),b-(b>x)) for a,b in es if a!=x and b!=x)

def extend(n,prev):
    seen=set(); result={}
    for es in prev.values():
        o,_,part=features(n-1,es)
        for arity in range(0 if o.count(0)<3 else 1,len(set(part))+1):
            for ends in combinations(range(n-1),arity):
                if len({part[i] for i in ends})!=arity:continue
                f=es+tuple((n-1,j) for j in ends)
                key=canon(n,f)
                if key in seen:continue
                seen.add(key)
                targets={b for a,b in f}
                if all(canon(n-1,delete(n,f,v)) in prev for v in range(n-1) if v not in targets):
                    result[key]=f
    return result

def shape(o,es):
    forks=[i for i,d in enumerate(o) if d>1]
    if len(forks)==1:return 'ternary'
    def after(x):
        s={x}
        for _ in o:s.update(b for a,b in es if a in s)
        return s
    return 'comparable' if forks[1] in after(forks[0]) or forks[0] in after(forks[1]) else 'incomparable'

def main():
    fs,fits,_,mins=classify()
    bad={k:e for k,e in fs.items() if fits[k] is None and features(7,e)[0].count(0)<=3}
    tables=[]
    for n in range(7,22):
        if n>7: bad=extend(n,bad)
        tables.append(bad)
        counts=Counter(); mx=0; samples=[]
        for es in bad.values():
            o,inn,part=features(n,es)
            internal=sum(a+b>=2 for a,b in zip(o,inn));mx=max(mx,internal)
            if o.count(0)==3 and len(set(part))==1 and sum(o[i]==0 and inn[i]==1 for i in range(n))==2:
                counts[shape(o,es),internal]+=1
            if internal>=5:samples.append((es,internal,o.count(0),len(set(part))))
        print(n,len(bad),'max nonleaves',mx,'bad >=5',len(samples),'target',dict(sorted(counts.items())),flush=True)
        if samples:print('example',samples[0],flush=True)
    return tables
if __name__=='__main__':main()
