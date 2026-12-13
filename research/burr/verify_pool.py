"""L10 independent stress tests. Vary 15 arcs in a K34, r=7, b=1.
Columns for pool rows: mask, hub, seven parents, worst local loss.
The numeric rows enumerate the c=5 budget boundary through b=10.
"""
from itertools import combinations
from math import factorial
V=range(34)
pairs=list(combinations(range(6),2))
def test():
    # Expected number of peelable orders, ignoring the hub, is <1.
    assert 65536**64*factorial(64) < 2**(64*63//2)
    for b in range(1,11):
        for s in range(1,b+1):
            delta=(b+1)*(2*b+5+s)-5*(2*b+31)
            assert (delta>=0)==(b>=10 or (b==9 and s>=2) or (b==8 and s>=6))
            print("price",b,s,delta)
    for mask in range(1<<15):
        inc=[0]*34
        for u,v in combinations(V,2):
            if ((mask>>pairs.index((u,v)))&1) if v<6 else v-u>17:
                u,v=v,u
            inc[v]|=1<<u
        H=list(V)
        P=[]
        for c in range(5,0,-1):
            bits=sum(1<<x for x in H)
            z=min(H,key=lambda x:(bits&inc[x]).bit_count())
            P.append(z)
            H.remove(z)
            drop={x for x in H if (inc[z]>>x)&1}
            if drop:drop.remove(min(drop))
            H=[x for x in H if x not in drop][:2+2**(c-1)]
            assert len(H)==2+2**(c-1)
        y=H.pop()
        P+=H
        assert len(set(P+[y]))==8
        worst=0
        for j in range(1,8):
            for U in combinations(P,j):
                B=(1<<y)+sum(1<<u for u in U)
                worst=max(worst,min((inc[u]&B).bit_count() for u in U))
        assert worst<=1
        print("pool", mask,y,*P,worst)
if __name__=='__main__':test()
