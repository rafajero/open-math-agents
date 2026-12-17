exec(open('stress.py').read().split('def common')[0])
from itertools import product
types=[]
for i,t in enumerate(q):
 assert 6 in t
 for z in A[i]-{h}:
  assert any(z not in a for a in A)
  assert all(any(z in a and u in a for a in A) for u in U)
  assert X-{6}<=N[6]
 for F in ([A[i]-{12},A[i]-{13}] if i<5 else [A[i]]):
  domains={v:F-N[v] for v in X-t}
  solutions=[]
  for vals in product(*domains.values()):
   g=dict(zip(domains,vals))
   if all({g[v] for v in y-t}==F-a for y,a in zip(q,A)):solutions.append(g)
  assert len(solutions)==1 and set(solutions[0].values())==F-{h}
  types.append([i,sorted(F),sorted(solutions[0].items())])
json.dump(types,open('closure.json','w'),indent=2)
print(len(types))
