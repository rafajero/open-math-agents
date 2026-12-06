"""A four-by-four local model, with the same truth value for each endpoint."""
from itertools import product
from collections import Counter
offsets=range(-2,3)
def rows(u,v,h):
    return {i for i in range(4) for j in range(4) if i+j==3+h and u>>i&1 and v>>j&1}
def ok(R,h):
    gaps={1,2} if h==0 else {abs(h)}
    return all(i+d not in R for i in R for d in gaps)
caps=[0]*5;best=-1;winners=[]
for u,v in product(range(16),repeat=2):
    R=[rows(u,v,h) for h in offsets]
    for k,(h,r) in enumerate(zip(offsets,R)):
        if ok(r,h):caps[k]=max(caps[k],len(r))
    if not all(ok(r,h) for h,r in zip(offsets,R)):continue
    val=sum(map(len,R))
    if val>best:best=val;winners=[]
    if val==best:winners.append((u,v,list(map(sorted,R))))
print('independent',caps,sum(caps),'joint',best,'maximizers',len(winners),'first',winners[0])
# Exact test on the minimal support forced by an anchor and the marked slots.
# The monotonicity of primality-witness predicates allows unmarked values to be
# set false for purposes of deciding whether the *specified hits* force a center.
def allowed(n,x,mask):
    w=2*n-x-18
    vals=[w+6*i for i in range(6)]
    S={x,x+6}|{v for i,v in enumerate(vals) if mask>>i&1}
    if any(v<2 for v in S):return False
    if any(((mask>>i)&1)!=int(v in S) for i,v in enumerate(vals)):return False
    if any(vals[i] in S and vals[i+2] in S for i in range(4)):return False
    for d in (6,12):
        for T in (2*n-d,2*n,2*n+d):
            P={p for p in S if 2*p<=T and T-p in S}
            if any(p+d in P for p in P):return False
    return True
for n,x in [(391,31),(392,383),(379,751),(484,193)]:
    print('six-center local masks',n,x,[m for m in range(64) if allowed(n,x,m)])
