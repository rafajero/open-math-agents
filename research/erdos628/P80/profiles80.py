from itertools import combinations,product
from collections import Counter
from verify_profiles import read
import json
T={i:Counter() for i in range(6,12)}
for l in open('ok'):
 n,r,q,_=read(l)
 a=sum(len(u&v)==1 for u,v in combinations(q,2))
 b=sum(not u&v for u,v in combinations(q,2))
 c=sum(len(u&v)==1 for u,v in combinations(q[:5],2))
 T[n][a,b,c]+=1
out={n:[sum(y.values()),*[min(x[i] for x in y) for i in range(3)],sum(v for x,v in y.items() if x[0]==0)] for n,y in T.items()}
print(out)
json.dump(out,open('profiles80.json','w'))
