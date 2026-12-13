"""Local L07 check. Vary only the 15 pairs inside 0..5 of K10.
Columns: mask, peeled z, hub y, parents, worst minimum loss."""
from itertools import combinations
V=set(range(10))
pairs=list(combinations(range(6),2))
def check():
    # A regular K7 defeats the old r+2 criterion, r=5,b=1:
    # deleting any one vertex leaves minimum indegree at least two.
    for v in range(7):
        assert min(sum((z-u)%7 in (1,2,3) for u in range(7) if u!=v)
                   for z in range(7) if z!=v)==2
    for mask in range(32768):
        out=[set() for _ in V]
        for u,v in combinations(range(10),2):
            flip=((mask>>pairs.index((u,v)))&1) if v<6 else (v-u>5)
            if flip:u,v=v,u
            out[u].add(v)
        inc=[V-out[u]-{u} for u in range(10)]
        z=min(range(10),key=lambda u:len(inc[u]))
        H=sorted(V-{z}-set(sorted(inc[z])[1:]))[:6]
        assert len(H)==6
        y=min(H,key=lambda u:len(out[u].intersection(H)))
        H.remove(y)
        H.remove(min(out[y].intersection(H) or H))
        P=sorted([z]+H)
        worst=max(min(len(inc[u].intersection(U+(y,))) for u in U)
                  for k in range(1,6) for U in combinations(P,k))
        assert worst<=1 and len(set(P+[y]))==6
        print(mask,z,y,*P,worst)
if __name__=='__main__':check()
