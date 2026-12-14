"""Target-only checks and fixed-path obstructions. No third party dependencies."""
from itertools import product, combinations
from json import dumps

def test(counts):
    S = [i for i,b in enumerate(counts) if b]
    old = all(i <= 2+2*sum(counts[:i]) for i in S)
    # On each tail the cheapest t-set consists of the first t indices.
    tails = True
    for j,i in enumerate(S):
        e = sum(counts[:i])
        if i <= 2+2*e:
            continue
        if not any(sum(S[j:j+t]) < t*t+2*t*e for t in range(1,len(S)-j+1)):
            tails = False
            break
    # Enumerate every nonempty subset of positions. For a fixed support
    # a request set using all leaves on it is hardest.
    joint = True
    for r in range(1,len(S)+1):
        for U in combinations(S,r):
            omitted = sum(counts)-sum(counts[i] for i in U)
            if U[0] <= 2+2*omitted:
                continue
            if not any(sum(Z)<t*t+2*t*omitted for t in range(1,r+1) for Z in combinations(U,t)):
                joint = False
    dense = 2*len(counts)<=3*len(S)
    assert joint == tails and (joint or not(old or dense))
    return [int(old),int(joint),int(dense)]

def limit(a):
    assert a>=2 and a%2==0
    g=a+3
    t=2*a
    c=g+t
    k=c+t
    n=2*k-2
    def arc(x,y):
        if x==y: return False
        if x>=c and y>=c: return x>y
        if x>=c: return y<g or x<c+t-1
        if y>=c: return not arc(y,x)
        if x<g and y<g: return x>y
        if x<g: return (x,y)!=(g-1,g)
        if y<g: return (y,x)==(g-1,g)
        i,j=x-g,y-g
        if i%2==j%2: return i>j
        if i%2: return (i//2-j//2)%a<a//2
        return not arc(y,x)
    assert all(arc(x,y)!=arc(y,x) for x,y in combinations(range(n),2))
    assert all(arc(i,i-1) for i in range(1,c))
    for i in range(c):
        assert 2*sum(arc(x,i) for x in range(n))+i>=2*k-3
        if i>=g:
            assert {x for x in range(c,n) if arc(x,i)}==set(range(c,c+t-1))
    assert c+k<=n
    assert all(arc(c+i,c+i-1) for i in range(1,c))
    assert all(arc(c+c+j,c+g+j) for j in range(t))
    return [c,t,n,t-1]

if __name__=='__main__':
    for c in range(2,13):
        for counts in product(range(3 if c<=7 else 2), repeat=c):
            if any(counts):
                print(dumps(['profile', ''.join(map(str,counts)), test(counts)]))
    for a in range(2,102,2):
        print(dumps(['limit',a,limit(a)]))
