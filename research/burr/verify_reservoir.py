"""Burr L04. Orient K9 joined to C5 (chromatic number 9+3=12).
Test the tree with three sources sharing a sink and one private leaf each.
Enumerate all 15 variable pairs between 6..8 and 9..13. A row records
the mask, maximal pool as a bit set, hub, parents and private leaves.
Run with Python 3.10+ and assertions enabled.
"""
from itertools import combinations,product
V=range(14)
def run(mask):
    E=[0]*14
    def arc(i,j): E[i]|=1<<j
    for i,j in combinations(range(9),2):
        if (i,j)==(0,2) or (i<3 and j>=6): arc(j,i)
        else: arc(i,j)
    for j in range(9,14):
        arc(j,9+(j-8)%5)
        for i in range(9):
            if i<3 or (i>=6 and mask>>(5*(i-6)+j-9)&1):arc(j,i)
            else: arc(i,j)
    assert sum(x.bit_count() for x in E)==86
    # Initial parents 0,1,2 and hub 3: every pair passes Hall,
    # but all three compete for the same two vertices.
    assert all(E[i].bit_count()==4 and E[i]&8 and E[i]&~15==48 for i in range(3))
    F=[]
    for x in V:
        if all(any((E[i]&~(A|1<<x)).bit_count()>3 for i in (*s,x))
               for j in range(3) for s in combinations(F,j)
               for A in [sum(1<<u for u in s)]):
            F.append(x)
    M=sum(1<<i for i in F)
    assert all((E[i]&~M).bit_count()<=3 and E[i].bit_count()<=5 for i in V if i not in F)
    for q in V:
        parents=[x for x in F if E[x]>>q&1][:3]
        if len(parents)<3:continue
        used={q,*parents}
        lists=[[y for y in V if y not in used and E[x]>>y&1] for x in parents]
        for leaves in product(*lists):
            if len(set(leaves))==3:
                assert len(used|set(leaves))==7
                assert all(E[x]>>q&1 and E[x]>>y&1 for x,y in zip(parents,leaves))
                return [mask,M,q,*parents,*leaves]
        raise AssertionError('Hall')
    raise AssertionError('hub')
if __name__=='__main__':
    for mask in range(1<<15): print(*run(mask))
