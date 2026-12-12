"""Finite verification of the inward spider construction, including actual arcs."""
import random,json,itertools
rng=random.Random(24290)
def test(key,lens,G):
    V=set(range(len(G)));e=max(sum(x<=2 for x in lens),max(lens)-2)
    c=min(V,key=lambda i:len(G[i]));O=set(G[c]);I=V-O-{c}
    assert len(V)==1+sum(lens)+e
    def path(S):
        # Insertion gives a Hamilton path on an arbitrary induced tournament.
        p=[]
        for x in sorted(S):
            p.insert(next((i for i,y in enumerate(p) if y in G[x]),len(p)),x)
        return p
    def endpath(S,r):
        # Find a path ending at a vertex with at least floor(|S|/2) predecessors
        # via suffix rotations increasing the number of forward arcs.
        p=path(S)
        while True:
            for j in range(len(p)-1,0,-1):
                if any(2*len(G[p[j]].intersection(p[i:j]))>j-i for i in range(j)):
                    i=next(i for i in range(j) if 2*len(G[p[j]].intersection(p[i:j]))>j-i)
                    p.insert(i,p.pop(j));break
            else:break
        return p[-r:]
    waiting=[];pure=[];arms=[]
    for a in sorted(lens,reverse=True):
        if a<=2 or len(O)<a-1:
            pure.append(a);continue
        p=endpath(O,a-1)
        waiting.append(p);O.difference_update(p)
    q=max(0,len(O)-e)
    assert 3*q<=len(O) and q<=pure.count(2)
    for _ in range(q):
        x=min(O,key=lambda x:len(G[x]&O));y=min(I&G[x])
        arms.append([x,y]);O.remove(x);I.remove(y);pure.remove(2)
    for p in waiting[::-1]:
        y=min(I&G[p[-1]]);I.remove(y);arms.append(p+[y])
    for a in pure:
        p=path(I)[:a];I.difference_update(p);arms.append(p)
    assert sorted(map(len,arms))==sorted(lens)
    assert len(set(sum(arms,[])+[c]))==sum(lens)+1
    assert all(y in G[x] for p in arms for x,y in zip(p,p[1:]+[c]))
    print(json.dumps(dict(key=key,lengths=lens,n=len(G),short_pairs=q,long=len(waiting),result='verified')))
for lens in ([1,1],[2,1],[3,1],[2,2],[4]):
    n=1+sum(lens)+max(sum(x<=2 for x in lens),max(lens)-2)
    for mask in range(1<<(n*(n-1)//2)):
        G=[set() for _ in range(n)]
        for j,(x,y) in enumerate(itertools.combinations(range(n),2)):
            if mask>>j&1:x,y=y,x
            G[x].add(y)
        test('all-'+str(lens)+'-'+str(mask),lens,G)
for k in range(250):
    lens=[rng.randint(1,2 if k%3==0 else 12) for _ in range(rng.randint(2,13))]
    n=1+sum(lens)+max(sum(x<=2 for x in lens),max(lens)-2)
    G=[set() for _ in range(n)]
    for x,y in itertools.combinations(range(n),2):
        if rng.getrandbits(1):x,y=y,x
        G[x].add(y)
    test('sample-'+str(k),lens,G)
