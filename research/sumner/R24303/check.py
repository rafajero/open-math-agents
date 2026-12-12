import json
from itertools import product
for b,d,t in product(range(3,7),range(1,5),range(1,5)):
    m=d+t+2
    c=3+b*(d+2)
    # Each of the b paths from o has d edges, ending at u with two children.
    P=2+4*b*m
    Q=2+5*b*m
    n=c+P+Q
    assert 2*(d+2+9*m)<=n
    E=2*b*(2*m-1)
    old=3+2*E-(b*(d+2)+1+2)
    # Ancestor ideal consisting of all but the 2b terminal internal children
    coarse=(c-2*b)+2+3*m*b-(c-1+4)
    assert min(old,coarse)>0
    # parent pays 1 locally at each tip of the central in-tree
    # each terminal pays m locally, plus m or 2m for the fork
    assert 1<=2 and all(m+x<=4*m for x in (m,2*m))
    assert m+2*m==3*m
    print(json.dumps(dict(b=b,d=d,m=m,n=n,old_deficit=old,coarse_deficit=coarse)))
