"""Exhaust all residue classes and extract a sharpness witness for each rule."""
from math import gcd
from itertools import pairwise

def measure(period):
    starts = [x for x in range(period) if gcd(x*(x+6),period)==1]
    good = [gcd(y*(y+12),period)==1 for y in range(period)]
    worst = [(0,None,None)]*3
    for n in range(period//2):
        m = 2 if 2*n%5 in (1,2) else 1
        pts = [[],[],[]]
        for x in starts:
            branches = [good[(2*n-6*j-x)%period] for j in range(4)]
            for arr, ok in zip(pts,(branches[0],any(branches),branches[0] and branches[m] and branches[3])):
                if ok:
                    arr.append(x)
        for k,row in enumerate(pts):
            for a,b in pairwise(row+[row[0]+period]):
                if b-a>worst[k][0]:
                    worst[k]=(b-a,n,a)
    return worst

if __name__=='__main__':
    for P in (30,210,2310):
        print(P,measure(P))
