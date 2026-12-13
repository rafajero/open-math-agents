"""L08. Local tests r=6, b=1 only. No search for a counterexample to Burr."""
from itertools import combinations
def loss(inc, y, P):
    # A maximizing set U witnesses failure when the returned value exceeds 1.
    return max((min(len(inc[u].intersection(U+(y,))) for u in U),U)
               for k in range(1,7) for U in combinations(P,k))
def paley():
    V=set(range(11))
    R={i*i%11 for i in range(1,11)}
    inc=[{u for u in V if (z-u)%11 in R} for z in range(11)]
    for y in sorted(V):
        for P in combinations(sorted(V-{y}),6):
            w,U=loss(inc,y,P)
            assert w>1
            print("K11",y,*P,w,*U)
def wide():
    V=set(range(18))
    pairs=list(combinations(range(6),2))
    for mask in range(1<<15):
        out=[set() for _ in V]
        for u,v in combinations(range(18),2):
            flip=((mask>>pairs.index((u,v)))&1) if v<6 else v-u>9
            if flip:u,v=v,u
            out[u].add(v)
        inc=[V-{v}-out[v] for v in range(18)]
        H=sorted(V)
        P=[]
        for n in [10,6]:
            z=min(H,key=lambda u:len(inc[u].intersection(H)))
            P.append(z)
            H=sorted(set(H)-{z}-set(sorted(inc[z].intersection(H))[1:]))[:n]
            assert len(H)==n
        y=min(H,key=lambda u:len(out[u].intersection(H)))
        H.remove(y)
        H.remove(min(out[y].intersection(H) or H))
        P+=H
        w,U=loss(inc,y,P)
        assert len(set([y]+P))==7 and w<=1
        print("K18",y,*P,w,*U)
if __name__=='__main__':
    paley()
    wide()
