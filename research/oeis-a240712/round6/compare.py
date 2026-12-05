from fractions import Fraction
from math import prod

def pass_at(n, x, j, p):
    return all(v % p for v in (x, x+6, 2*n-6*j-x, 2*n-6*j-x+12))

def gap(points, period):
    return max(b-a for a,b in zip(points, points[1:]+[points[0]+period]))

def compare7():
    maxima = [0]*3
    examples = [None]*3
    for n in range(105):
        middle = 2 if 2*n%5 in (1,2) else 1
        sets = [set(x for x in range(210) if all(pass_at(n,x,j,p) for p in (2,3,5,7))) for j in range(4)]
        for i, pts in enumerate((sets[0], set.union(*sets), sets[0]&sets[middle]&sets[3])):
            g = gap(sorted(pts),210)
            if g > maxima[i]:
                maxima[i], examples[i] = g,n
    print("z=7, fixed/free/triple; worst gaps and sample n:", maxima,examples)

def bounds(z,r):
    primes=[p for p in range(2,z+1) if all(p%d for d in range(2,int(p**.5)+1))]
    wheel=7
    W=prod(p for p in primes if p<=wheel)
    tail=[p for p in primes if p>wheel]
    delta=prod((Fraction(p-r,p) for p in tail),start=Fraction(1))
    ie=W*((((1+r)**len(tail)-1)//delta)+1)
    return min(prod(primes),ie)
if __name__=="__main__":
    compare7()
    for z in (13,31,47,97):
        print(z,bounds(z,4),bounds(z,7))
