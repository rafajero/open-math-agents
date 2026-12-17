import json,itertools as it
from collections import Counter
u=json.load(open('strong82.json'))
N=u['r']['N'];V=set(range(N)); L=u['full'];G=[set() for i in range(N)]
for i,j in L:
 assert i!=j and j not in G[i]
 G[i].add(j);G[j].add(i)
def verify(f,k,D):
 assert len(f)==N and all(v is None if i in D else type(v)==int and 0<=v<k for i,v in enumerate(f))
 assert all(i in D or j in D or f[i]!=f[j] for i,j in L)
verify(u['seven'],7,set())
for p in u['paints']:verify(p['f'],5,set(p['del']))
a,b,c,t=u['R']
T=(G[a]|G[c])&(G[b]|G[t])
assert T==set(u['force']) and len(T)==33
E,D=u['paints'][-2:];x=u['x'];Q={u['X'][0],u['X'][5],x,u['h']}
assert all(i in G[j] for i,j in it.combinations(Q,2))
out={}
for s in (E,D):
 p=s['f'];S=set(s['del']);A=set.intersection(*(G[i] for i in S))
 assert len(A)==5 and len({p[i] for i in A})==5
 for w in A:assert {p[i] for i in G[w]-S}==set(range(5))-{p[w]}
 K=[]
 for i,j in it.combinations(range(5),2):
  rem={v for v in V-S if p[v] in (i,j)}
  U={v for v in A if p[v] in (i,j)}
  r=next(iter(U));seen={r};todo=[r]
  while todo:
   v=todo.pop();Z=G[v]&rem-seen;seen|=Z;todo+=list(Z)
  assert U<=seen
  K.append([i,j,len(seen)])
 out[str(s['del'])]=K
f,g=E['f'],D['f'];e,d=set(E['del']),set(D['del'])
R=V-d-e
def bip(I):
 b={}
 for a in I:
  if a in b:continue
  b[a]=0;todo=[a]
  while todo:
   i=todo.pop()
   for j in G[i]&I:
    if j not in b:b[j]=1-b[i];todo.append(j)
    elif b[i]==b[j]:return False
 return True
trials=[]
for l in it.permutations(range(5)):
 I={i for i in R if l[g[i]]!=f[i]}
 cf=[(i,j) for i in e for j in (G[i]&d) if l[g[i]]==f[j]]
 trials.append([l,len(I),len(Q-I),len(cf),bip(I)])
out['comparisons']=trials
json.dump(out,open('strongTests.json','w'))
print('all tests passed',Counter(i[-1] for i in trials),'K4',[i for i in trials if i[2]==4])
