"""Give each requested pair of representatives its own 3-edge Kempe path.
The old witness colourings extend, but they fail the directed test."""
from test69 import *
from faces import twin
def main():
 z=json.loads((root/'faces22.json').read_text());G,f,L,*_=twin(22,8)
 n=len(G);es=[];C=lambda Q:set.intersection(*(G[x] for x in Q))
 for Q in L:
  for x,y in combinations(sorted(C(Q)),2):
   v=len(G);w=v+1
   G.extend([{x,w},{v,y}]);G[x].add(v);G[y].add(w);es.append((x,v,w,y))
 def extend(g):
  h=list(g)
  for x,v,w,y in es:
   if g[x]!=g[y] and min(g[x],g[y])>=0:h.extend((g[y],g[x]))
   else:
    j=min({0,1,2}-{g[x]});h.extend((j,min({0,1,2}-{j,g[y]})))
  assert all(h[x]!=h[v] or min(h[x],h[v])<0 for x in range(n,len(G)) for v in G[x])
  return h
 full=extend(z['full']); assert max(full)==3
 ff=extend([f[i] for i in range(n)]); assert max(ff)==4
 assert all(not G[u]&G[v] for u in range(n,len(G)) for v in G[u])
 result=Counter(namecount=1)
 for rec in z['witnesses']:
  g=extend(rec['g']);result['extended']+=1
  Q=tuple(rec['T']);P=C(Q)
  assert set(rec['B'])<=P and len({g[x] for x in rec['B']})==5
  if Q not in L:continue
  assert len(P)==5
  result['Q']+=1
  a={x:min(set(Q)-G[x]) for x in range(n) if x not in P and x not in Q}
  for x,v,w,y in es:a[v]=Q[0];a[w]=Q[-1]
  for x,y in permutations(P,2):
   r,s=g[x],g[y];assert r!=s
   def run(directed):
    stack=[x];seen={x}
    while stack:
     j=stack.pop()
     for k in G[j]-seen:
      if g[k] not in (r,s):continue
      if directed and g[j]==s and a.get(j)!=a.get(k):continue
      if not directed and {j,k}=={1,2}:continue
      stack.append(k);seen.add(k)
    return seen
   assert y in run(False);result['ordered_bypass']+=1
   Z=run(True)
   assert y not in Z
   result['no_route']+=1
   rem=sorted(set(range(5))-{r,s})
   c=[Q.index(i) if i in Q else 4+rem.index(g[i]) if g[i] in rem else
      3 if ((i in Z)==(g[i]==r)) else Q.index(a[i]) for i in range(len(G))]
   assert max(c)<=6 and all(c[i]!=c[j] for i in range(len(G)) for j in G[i])
   result['checked_rank7_upper']+=1
 del result['namecount']
 return dict(name='augmented',order=len(G),chi=4,omega=4,paths=len(es),**result)
if __name__=='__main__':
 d=main();print(d);Path('paths.json').write_text(json.dumps(d,indent=2))
