from verify_profiles import read
from collections import Counter,defaultdict
from itertools import combinations
import json
exec(open('crosscheck.py').read().split('seen=set()')[0])
H=defaultdict(Counter);six=set()
def test(q,f):
 n=len(q); m=Counter();loss=defaultdict(set)
 for i,t in enumerate(q):
  for z in f[i]:
   r=set.union(set(),*(t&q[j] for j in range(n) if z not in f[j]))
   if r:m['blocked']+=1
   m['pairs']+=len(r);m['cols']+=1
   for y in t:
    if r-{y}:loss[(tuple(sorted(t-{y})),z)].add(y)
 for k,v in loss.items():
  m['lost']+=len(v)
  assert all(y not in k[0] for y in v)
 m['turns']=len(loss);m['max']=max(map(len,loss.values()),default=0)
 return m
for line in open('ok'):
 n,r,q,strips=read(line)
 f=[{j for j,m in enumerate(r+(31,31)) if (m>>i)&1} for i in range(n)]
 m=test(q,f)
 H[n].update(m)
 H[n]['max'+str(m['max'])]+=1
 if n==6:
  _,r,c=key(line)
  six.add((canonical(n,r,c),*(m[k] for k in ['blocked','pairs','lost','turns','max'])))
exec(open('stress.py').read().split('N=[')[0])
base=test(q,[a-{h} for a in A])
print(H,base, [a[1:] for a in sorted(six)])
js=json.load(open('transfer.json'))
assert all(m['blocked']==js['overlap'][str(n)] and m['cols']==js['total'][str(n)] for n,m in H.items())
for m in H.values():del m['max']
json.dump(dict(by_order=H,example=base,six=sorted(six)),open('project.json','w'),indent=2)
