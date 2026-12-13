"""L05, k=15. K25 joined to C5 has chromatic number 28.
Arc 0->1 passes the second alternative of jointEdge, but its lists
do not suffice to embed loads 3,3,2 vs 1 with that arc. Exhibit another
embedding. Each mask varies 15 edges between 9..11 and 25..29.
Outputs mask, number of blocked choices, and a full 15-vertex copy.
"""
from itertools import combinations,product
V=set(range(30))
def run(mask):
    O=[set() for i in V]
    P=set(range(2,5));Q=set(range(5,9));R=set(range(9,13))
    L=set(range(13,23));Z=set(range(23,30))
    def cross(X,Y):
        for i in X: O[i].update(Y)
    cross({0},P|L|{1});cross(Q|R|Z,{0})
    cross({1},P|L|R);cross(Q|Z,{1})
    cross(P,L|Z);cross(Q|R,P)
    cross(L,Q|R|Z);cross(Q,R|Z)
    for i in P:O[i].add(2+(i-1)%3)
    for i,j in combinations(sorted(L),2):
        if j-i<=5:O[i].add(j)
        else:O[j].add(i)
    for S in [Q,R,Z]:
        for i,j in combinations(sorted(S),2):
            if i<25:O[i].add(j)
    for i in range(25,30):O[i].add(25+(i-24)%5)
    for i,j in product(sorted(R),sorted(Z)):
        if i<=11 and j>=25 and mask>>(5*(i-9)+j-25)&1:O[j].add(i)
        else:O[i].add(j)
    I=[{i for i in V if j in O[i]} for j in V]
    assert all(i not in O[i] and not O[i]&I[i] and len(O[i])+len(I[i])==(29 if i<25 else 27) for i in V)
    assert {z for z in O[0] if len(I[z])>10}==P|{1}
    assert {z for z in I[1] if len(O[z])>13}==Q|{0}
    # Both lists pass before erasure. Only P remains on the left.
    blocked=0
    for w in Q:
        C=P|{0,1,w}
        assert all(I[i]-C==(Q|R)-{w} for i in P)
        assert len(set.union(*(I[i]-C for i in P)))==7
        blocked+=1
    # Direct witness using the other central edge found by the search.
    for x in sorted(V):
        for y in sorted(O[x]):
            if x==0 and y==1:continue
            for A in combinations(sorted(O[x]-{y}),3):
                for w in sorted(I[y]-{x,*A}):
                    C={x,y,w,*A}
                    free=V-C
                    leaves=[]
                    for z,n in zip((*A,w),(3,3,2,1)):
                        choices=sorted(free & (O[z] if z==w else I[z]))
                        if len(choices)<n:break
                        leaves.extend(choices[:n]);free.difference_update(choices[:n])
                    else:
                        result=[x,y,*A,w,*leaves]
                        assert len(set(result))==15
                        assert all(result[j] in O[result[i]] for i,j in
                        [(0,1),(0,2),(0,3),(0,4),(5,1),(6,2),(7,2),(8,2),(9,3),(10,3),(11,3),(12,4),(13,4),(5,14)])
                        return [mask,blocked,*result]
    raise AssertionError(mask)
if __name__=='__main__':
    for mask in range(32768):print(*run(mask))
