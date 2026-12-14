"""Compare three target-side Hall tests and rotate fixed-path obstructions."""
from itertools import product, combinations
from json import dumps

def budgets(c):
    table = [(10**6,)*3]
    for m in range(1,1<<c):
        S=[i for i in range(c) if (m>>i)&1]
        t=len(S)
        # Equivalent thresholds on the number of omitted leaves.
        basic=max(0,(S[0]-1)//2)
        old=(sum(S)-t*t)//(2*t)+1
        loss=sum(i>0 and i-1 not in S for i in S)
        cost=sum((i+1)//2 for i in S)-t*(t+1)//2-loss
        extra=int(c>=3 and c-1 in S and 0 not in S)
        ans=[old,cost//t+1,(cost-extra)//t+1]
        # Any subset can witness the sum inequality. For minima, taking
        # the scalar option on a subset never beats it on the full set.
        for i in S:
            smaller=table[m^(1<<i)]
            ans=[min(basic,x,y) for x,y in zip(ans,smaller)]
        table.append(tuple(ans))
    return table

def checks(a,B):
    S=sum(1<<i for i,v in enumerate(a) if v)
    ans=[True]*3
    m=S
    while m:
        # All leaves at the chosen positions give the hardest request set.
        e=sum(v for i,v in enumerate(a) if not ((m>>i)&1))
        for z,required in enumerate(B[m]):
            if e<required: ans[z]=False
        m=(m-1)&S
    assert ans[0]<=ans[1]<=ans[2]
    if ans[2] and not ans[1]:
        assert len(a)<=2*sum(a)+3
    return list(map(int,ans))

def cut(a):
    c=len(a)
    j=max(range(c),key=lambda i:i+2*sum(a[i:]))
    b=a[j:]+a[:j]
    assert all(i<=2+2*sum(b[:i]) for i,n in enumerate(b) if n)
    return j

def repair(a):
    g=a+3
    d=2*a
    c=g+d
    k=c+d
    n=2*k-2
    # Same orientation as verify_joint.py, written independently by blocks.
    def edge(x,y):
        if x==y: return False
        if x<y: return not edge(y,x)
        if y>=c: return True
        if x>=c: return y<g or x<c+d-1
        if x<g: return True
        if y<g: return y==g-1 and x==g
        X,Y=x-g,y-g
        if X%2==Y%2: return True
        if X%2: return (X//2-Y//2)%a<a//2
        return (Y//2-X//2)%a>=a//2
    assert all(edge(i,i-1) for i in range(1,c)) and edge(0,c-1)
    assert all(2*sum(edge(j,i) for j in range(n))+i>=2*k-3 for i in range(c))
    assert all({j for j in range(c,n) if edge(j,i)}==set(range(c,c+d-1)) for i in range(g,c))
    j=cut([0]*g+[1]*d)
    assert j==g
    p=[(i-j)%c for i in range(c)]
    assert sorted(p)==list(range(c)) and all(edge(p[i],p[i-1]) for i in range(1,c))
    leaves=[c+d-1]+list(range(c,c+d-1))
    assert len(set(p+leaves))==k and max(leaves)<n
    assert all(edge(v,p[g+i]) for i,v in enumerate(leaves))
    return [c,d,n,j]

def obstruction(a,B,broken):
    # Build a tournament certifying that the degree-qualified path can fail.
    c,d=len(a),sum(a)
    k=c+d
    n=2*k-2
    m=sum(1<<i for i,v in enumerate(a) if v)
    mask=m
    while m:
        U=[i for i in range(c) if m>>i&1]
        j=sum(a[i] for i in U)
        if d-j<B[m][1+int(broken)]: break
        m=(m-1)&mask
    assert m and c>=4 and 0 not in U
    fixed={(i,i-1) for i in range(1,c)}
    if broken: fixed.add((c-1,0))
    mate={}
    def extend(i,seen):
        for v in range(c):
            if i==v or (i,v) in fixed: continue
            pair=(min(i,v),max(i,v))
            if pair in seen: continue
            seen.add(pair)
            if pair not in mate or extend(mate[pair],seen):
                mate[pair]=i
                return True
        return False
    for i in U:
        for _ in range(c+d-j-(i+1)//2): assert extend(i,set())
    A=set(fixed)
    for (x,y),v in mate.items():
        A.add((x+y-v,v))
    for x,y in combinations(range(c),2):
        if (x,y) not in A: A.add((y,x))
    for x in range(c,n):
        for y in range(x):
            if y in U and x>=c+j-1: A.add((y,x))
            else: A.add((x,y))
    assert all(((x,y) in A)!=((y,x) in A) for x,y in combinations(range(n),2))
    assert all(2*sum((x,i) in A for x in range(n))+i>=2*k-3 for i in range(c))
    assert len({x for i in U for x in range(c,n) if (x,i) in A})==j-1
    assert ((0,c-1) in A)!=broken
    # A different copy exists on vertex zero and external vertices.
    alt=[0]+list(range(c,c+k-1))
    assert len(set(alt))==k and all((y,x) in A for x,y in combinations(alt,2))
    if not broken:
        s=cut(a)
        p=[(i-s)%c for i in range(c)]
        assert all((p[i],p[i-1]) in A for i in range(1,c))
        used=set(p)
        for i in sorted(range(c),key=lambda i:p[i],reverse=True):
            for _ in range(a[i]):
                available=[x for x in range(c,n) if x not in used and (x,p[i]) in A]
                assert available
                used.add(available[0])
        assert len(used)==k
    bits=sum(1<<b for b,(x,y) in enumerate(combinations(range(c),2)) if (x,y) in A)
    return [m,j,hex(bits)]

if __name__=="__main__":
    for c in range(2,13):
        B=budgets(c)
        for a in product(range(3 if c<=7 else 2),repeat=c):
            if any(a):
                old,fixed,turn=checks(a,B)
                j=cut(a) if c<=2*sum(a)+3 else None
                w=obstruction(a,B,not turn) if not fixed else None
                print(dumps(["profile","".join(map(str,a)),[old,fixed,turn,j,w]]))
    for a in range(2,102,2):
        print(dumps(["repair",a,repair(a)]))
