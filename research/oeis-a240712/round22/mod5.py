"""Certify a maximum cycle mean by feasible integer potentials and an attaining cycle."""
import csv
from pathlib import Path
from fractions import Fraction
import numpy as np
ROOT=Path(__file__).resolve().parent
def read_edges():
    with (ROOT.parent/'round21/edges.csv').open() as stream:
        return [tuple(map(int,r)) for r in list(csv.reader(stream))[1:]]
def masks(s,t):
    return s%8+8*((t%8)//4), s//8+8*((t//8)//4)
def graph(n):
    edges=[]
    for x in range(5):
        for s,t,w in read_edges():
            u,v=masks(s,t)
            if any((u>>i&1 and (x+i)%5==0) or (v>>i&1 and (2*n-x-i)%5==0) for i in range(4)):continue
            edges.append((64*x+s,64*((x+1)%5)+t,w))
    return edges
def certify(n):
    edges=graph(n)
    s,t,w=np.array(edges).T
    def solve(a,b):
        p=np.zeros(320,dtype=np.int64)
        for _ in range(320):
            z=p.copy();np.maximum.at(z,t,p[s]+b*w-a)
            if np.array_equal(z,p):return p
            p=z
    qs=sorted({Fraction(a,b) for b in range(5,321,5) for a in range(3*b,5*b+1)}|{Fraction(0),Fraction(1),Fraction(2)}|{Fraction(a,b) for b in range(5,321,5) for a in range(1,3*b)})
    lo,hi=0,len(qs)-1
    while lo<hi:
        m=(lo+hi)//2;q=qs[m]
        if solve(q.numerator,q.denominator) is None:lo=m+1
        else:hi=m
    q=qs[lo];a,b=q.numerator,q.denominator;p=solve(a,b)
    # Each remaining vertex after pruning sinks can reach a tight cycle.
    links={z:[] for z in range(320)}
    for z,y,w in edges:
        if p[z]+b*w-a==p[y]:links[z].append((y,w))
    live=set(links)
    while True:
        small={z for z in live if any(y in live for y,w in links[z])}
        if small==live:break
        live=small
    z=min(live);seen={};path=[]
    while z not in seen:
        seen[z]=len(path);y,w=next((y,w) for y,w in links[z] if y in live)
        path.append((z,y,w));z=y
    cyc=path[seen[z]:]
    assert sum(w for z,y,w in cyc)*b==a*len(cyc)
    print(n,len(edges),q,max(p),len(cyc),flush=True)
    return a,b,list(map(int,p)),cyc
if __name__=='__main__':
    import json
    (ROOT/'certificates.json').write_text(json.dumps([certify(n) for n in range(5)]))
