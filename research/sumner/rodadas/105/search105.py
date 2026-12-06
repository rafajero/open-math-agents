"""Four-sink census, inheriting the forest canonical form and deletion test from R104."""
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'104'))
from search104 import canon,classify,features,delete
from certify104 import ordered
from itertools import product

def extensions(n,es):
    o,_,p=features(n,es)
    groups=[[v for v in range(n) if p[v]==k] for k in dict.fromkeys(p)]
    for choices in product(*[[-1]+g for g in groups]):
        dest=[x for x in choices if x>=0]
        if not dest and o.count(0)>=4:continue
        yield sum(1<<x for x in dest),es+tuple((n,x) for x in dest)

def advance(n,prev):
    seen=set(); ans={}
    for es in prev.values():
        for _,f in extensions(n-1,es):
            k=canon(n,f)
            if k in seen:continue
            seen.add(k)
            dest={b for a,b in f}
            if all(canon(n-1,delete(n,f,i)) in prev for i in range(n-1) if i not in dest):ans[k]=f
    return ans

def main():
    fs,ok,_,_=classify()
    bad={k:es for k,es in fs.items() if ok[k] is None and features(7,es)[0].count(0)<=4}
    tabs=[]
    for n in range(7,15):
        if n>7:bad=advance(n,bad)
        tabs.append(bad)
        kinds=Counter(); mx=0;aux=0
        for es in bad.values():
            o,i,cc=features(n,es); m=sum(a+b>=2 for a,b in zip(o,i))
            mx=max(m,mx);aux+=int(m>=5)
            if n==10 and m>=5 and sum(a==0 and b==1 for a,b in zip(o,i))==2:
                print('minimum target obstruction', es)
            if len(set(cc))==1 and o.count(0)==4 and sum(a==0 and b==1 for a,b in zip(o,i))==2:
                kinds[tuple(sorted(x for x in o if x>1)),m]+=1
        print(n,'bad',len(bad),'max',mx,'five+',aux,'target',dict(kinds),flush=True)
    return tabs
if __name__=='__main__':main()
