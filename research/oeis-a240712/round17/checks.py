"""Exact minimum smaller summand in a mixed representation, and modular masks."""
import csv
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path


root = Path(__file__).parent
limit = 1_000_000
with (root.parent / 'round15/diagonal.csv').open() as f:
    blocked = {int(row['residue_mod_2310']) for row in csv.DictReader(f)
               if int(row['viable_of_27']) == 0}

prime = bytearray(b'\x01')*(2*limit+13)
prime[:2] = bytes(2)
for p in range(2,isqrt(len(prime)-1)+1):
    if prime[p]:
        prime[p*p::p] = bytes(len(prime[p*p::p]))

def endpoint(p,d):
    return prime[p] and (prime[p+d] or (p>=d and prime[p-d]))

types = bytearray((bool(endpoint(p,6)) + 2*bool(endpoint(p,12))) for p in range(2*limit+1))
def minimum(n):
    for p in anchors:
        if p>n: break
        q=2*n-p
        if (types[p]&1 and types[q]&2) or (types[p]&2 and types[q]&1):
            return p
    return 0

anchors = [i for i,t in enumerate(types[:limit+1]) if t]
groups = {'blocked':Counter(), '330':Counter()}
extreme = {key:(0,[]) for key in groups}
for n in range(301,limit+1):
    if n%2310 not in blocked: continue
    p = minimum(n)
    for key in (['blocked','330'] if n%330==0 else ['blocked']):
        groups[key][p]+=1
        best,indices=extreme[key]
        if p>best: extreme[key]=(p,[n])
        elif p==best: indices.append(n)
with (root/'minimum.csv').open('w',newline='') as f:
    w=csv.writer(f); w.writerow(['minimum_smaller_summand_0_means_missing','all_blocked','multiples_330'])
    for p in sorted(groups['blocked']): w.writerow([p,groups['blocked'][p],groups['330'][p]])
for key,g in groups.items():
    print(key,sum(g.values()),'missing',g[0],'max',extreme[key])
    for n in extreme[key][1]:
        p=minimum(n);q=2*n-p
        print(n,p,q,'types',types[p],types[q])

# A residue of x survives iff in every prime coordinate it is outside this forbidden set.
primes=(2,3,5,7,11)
def local(n,j,p):
    s=2*n-6*j
    return set(range(p)) - {v%p for v in (0,-6,s,s+12)}
def count(n,j):return prod(len(local(n,j,p)) for p in primes)
unit=[gcd(i,2310)==1 for i in range(2310)]
xs=[x for x in range(2310) if unit[x] and unit[(x+6)%2310]]
hist=Counter()
for n in range(2310):
    for j in range(4):
        s=2*n-6*j
        c=count(n,j)
        assert c==sum(unit[(s-x)%2310] and unit[(s-x+12)%2310] for x in xs)
        hist[j,c]+=1
with (root/'wheel.csv').open('w',newline='') as f:
    w=csv.writer(f);w.writerow(['j','surviving_x_residues','number_of_target_residues'])
    for (j,c),freq in sorted(hist.items()):w.writerow([j,c,freq])
print('wheel',[(j,min(c for k,c in hist if k==j),max(c for k,c in hist if k==j)) for j in range(4)])

# Independent four-shift enumeration at every reported extremum.
for n in {561514,593340,818730}:
    best=n+1
    for j in range(4):
        s=2*n-6*j
        for x in range(3,s-2,2):
            y=s-x
            if not (prime[x] and prime[x+6] and prime[y] and prime[y+12]): continue
            p=x+6*(j%2)
            q=y+12*(j//2)
            assert p+q==2*n
            best=min(best,p,q)
    assert best==minimum(n)
