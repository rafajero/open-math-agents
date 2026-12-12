"""Compatibility witness for selected necessary conditions, not for nonembedding."""
import itertools,json
I=set(range(31)); H=set(range(19)); Q=set(range(31,35)); v=35
V=I|Q|{v}; G={x:set() for x in V}
def arc(x,y):
    assert x!=y and x not in G[y] and y not in G[x]
    G[x].add(y)
for x in H:
    for d in {t*t%19 for t in range(1,19)}:arc(x,(x+d)%19)
C=[set(range(19+3*i,22+3*i)) for i in range(3)]+[{28,29}]
for i in range(3):
    for x in C[i]:
        arc(x,19+3*i+(x-19+1)%3)
        for y in C[(i+1)%3]:arc(x,y)
for x in C[3]:
    for y in C[0]:arc(x,y)
    for y in C[1]|C[2]:arc(x,y) if x==29 and y==22 else arc(y,x)
arc(28,29)
for x in I-H-{30}:arc(30,x)
for x in I-H:
    for y in H:arc(x,y) if y==x-19 else arc(y,x)
for x in I:
    arc(x,v)
    for q in Q:arc(x,q) if x in H|{30}|C[q-31] else arc(q,x)
for q in Q:
    arc(v,q);arc(q,31+(q-30)%4)
arc(31,33);arc(32,34)
assert sum(map(len,G.values()))==630
assert min(map(len,G.values()))==4 and min(35-len(G[x]) for x in V)>=9
assert all(len(G[q])<=16 for q in Q)
assert all(G[x]&G[y] for x,y in itertools.combinations(V,2))
assert all(len(G[y])>=25 and Q<=G[y] for y in H)
assert sum(len(G[x]&Q)==1 for x in I)==11
assert all(any(c<=G[x] and len(c)==3 for c in C) for x in I)
for x in V:
    for y in V-{x}:
        S={y}
        while True:
            B=(S|set.union(*(G[u] for u in S)))-{x}
            if B==S: break
            S=B
        assert S==V-{x}
for a in itertools.combinations(sorted(I),3):
    b=sorted(y for y in H if set(a)<=G[y])
    assert b
    print(json.dumps(dict(key='-'.join(map(str,a)),pred=b,result='verified')))
