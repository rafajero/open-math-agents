"""Constructive check of the final fork. Run with Python 3."""
from itertools import combinations
from random import Random
from json import dumps

def host(n,seed):
    # Join K_(n-3) with a five-cycle, or use K_n.
    cycle=seed%2==1 and n>=4
    r=Random(seed)
    N=n+2 if cycle else n
    out=[set() for _ in range(N)]
    for i,j in combinations(range(N),2):
        if cycle and j<5 and j-i not in (1,4): continue
        if r.randrange(2): out[i].add(j)
        else: out[j].add(i)
    return out

def run(c,d,seed):
    m=c+d-2
    out=host(2*(m+1)+2,seed)
    V=range(len(out))
    inc=[{y for y in V if x in out[y]} for x in V]
    f=[0]*len(V)
    t=[None]*len(V)
    def count(x,j): return sum(f[y]==j for y in out[x])
    def enough(x,j): return j==0 or count(x,j)>=1+(j==1)
    moves=0
    for s in range(c):
        pool={x for x in V if f[x]==0 or f[x]>s}
        while True:
            x=next((x for x in V if f[x]==s+1 and enough(x,s+1)),None)
            if x is not None:
                marked={x}
                todo=[x]
                while todo:
                    y=todo.pop()
                    for z in inc[y]:
                        if f[z]==f[y]+1 and z not in marked:
                            marked.add(z)
                            todo.append(z)
                for z in marked: f[z]+=1
                moves+=1
            else:
                x=next((x for x in V if not f[x] and len(inc[x]&pool)+s>=m+1
                        and enough(x,s)),None)
                if x is None: break
                f[x]=s+1
                t[x]=s
            assert all(f[x]<=1 or enough(x,f[x]-1) for x in V)
            if max(f)<c: continue
            p=[f.index(c)]
            while len(p)<c-1:
                p.append(min(y for y in out[p[-1]] if f[y]==f[p[-1]]-1))
            y,w=sorted(z for z in out[p[-1]] if f[z]==1)[:2]
            if y in out[w]: y,w=w,y
            p=[y]+p[::-1]
            base=p+[w]
            assert len(set(base))==c+1 and w in out[p[1]] and y not in out[w]
            assert all(p[i-1] in out[p[i]] for i in range(1,c))
            for v in base:
                assert t[v]<f[v] and sum(not f[z] or f[z]>t[v] for z in inc[v])+t[v]>=m+1
            slots=[inc[v]-set(base) for v in base]
            assert min(map(len,slots[:-1]))>=d and len(slots[-1])>=d-1
            # Vary between concentrated, split and random requests.
            rng=Random(757*seed+c)
            a=[(c if seed%4==0 else (c if i%2 else 0) if seed%4==1 else rng.randrange(c+1))
               for i in range(d)]
            flip=bool(a) and all(i==c for i in a)
            if flip: base[0],base[-1]=base[-1],base[0]
            assert all(base[i-1] in out[base[i]] for i in range(1,c))
            assert base[-1] in out[base[1]]
            used=set(base)
            leaves=[]
            for i in sorted(a,key=lambda i:len(inc[base[i]]-set(base))):
                v=min(inc[base[i]]-used)
                used.add(v)
                leaves.append([i,v])
            assert len(used)==c+1+d and all(base[i] in out[v] for i,v in leaves)
            return [base,leaves,s,moves,len(slots[-1]),int(flip)]
        assert all(not enough(x,f[x]) for x in V if 0<f[x]<=s+1)
    raise AssertionError("no fork")

if __name__=="__main__":
    for c in range(2,13):
        for d in range(7):
            for seed in range(32):
                print(dumps(['join' if seed%2 else 'tournament',f'{c}-{d}-{seed}',run(c,d,seed)]))
