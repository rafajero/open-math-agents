"""P72. Extend all recorded witnesses and test all ordered pairs of singleton fibres."""
from pathlib import Path
import sys,json,itertools,collections
root=Path(sys.argv[1] if len(sys.argv)>1 else '../P68')
sys.path.insert(0,str(root.absolute()))
from independent import cases
def model(index,shift,rich):
 name,build,args=cases[index]
 d=json.loads((root/(name+'.json')).read_text())
 G,f,L,O,R,pr=build(*args)
 n=len(G);H={0,1,2};K=set(range(5));S={0,1,2}
 def com(T):return set.intersection(*(G[t] for t in T))
 def add(N):
  v=len(G);G.append(set(N))
  for x in N:G[x].add(v)
  f[v]=min(K-{f[x] for x in N})
  return v
 paths=[];frames={};allQ=set(map(frozenset,L))
 for Q in L:
  P=sorted(com(Q));assert len(P)==5 and 0 in P
  for i,j in itertools.combinations(range(5),2):
   a,b=P[i],P[j];z=Q[(i+j+shift)%3]
   x=add((set(Q)-{z})|{b});y=add((set(Q)-{z})|{a,x})
   G[x].add(y)
   paths.append((frozenset(Q),a,b,x,y,z))
 baseN=len(G); planes=[]; leaves=[]
 def link(x,y):G[x].add(y);G[y].add(x)
 D={0,1,4,14,16}
 assert len({(a-b)%21 for a,b in itertools.permutations(D,2)})==20
 def shade(col,x,y,A,B):
  free=K-{col[x],col[y]}
  i,j=col[A[0]],col[B[0]]
  if i<0:i=min(free-{j})
  if j<0:j=min(free-{i})
  assert i in free and j in free and i!=j
  for a in A[1:]:col[a]=i
  for b in B[1:]:col[b]=j
 if rich:
  for Q,p,r,x,y,z in paths:
   a,b=sorted(Q-{z})
   A=[a]+[add({x,y}) for _ in range(20)]
   B=[b]+[add({x,y}) for _ in range(20)]
   for i in range(21):
    for d0 in D:link(A[i],B[(i+d0)%21])
   shade(f,x,y,A,B)
   planes.append((x,y,A,B))
   R=set(A+B);assert R==com({x,y})
   assert all(len(G[v]&R)==5 and all(len(G[v]&R&G[w])<=1 for w in R-{v}) for v in R)
   for v in R:
    nbr=G[v]&R; pal={w:i for i,w in enumerate(sorted(nbr))}
    same=set(A if v in A else B)
    for w in R-nbr-{v}:pal[w]=min({0,1}-{pal[j] for j in G[w]&nbr}) if w in same else 2
    assert all(pal[w]!=pal[j] for w in R-{v} for j in G[w]&R-{v})
    for d0 in range(5):
     e=x if d0<3 else y
     leaf=add({v,e});leaves.append((leaf,v,e))
     assert leaf not in R and G[leaf]=={v,e}
   assert 5*(len(R)-1)==205
 W=set(range(len(G)))
 edges=[(x,y) for x in W for y in G[x] if x<y]
 assert all(f[x]!=f[y] for x,y in edges if x>=3)
 tri={(x,y,z):com((x,y,z)) for x,y in edges for z in G[x]&G[y] if y<z}
 assert all(not G[x]&N for N in tri.values() for x in N)
 for Q,a,b,x,y,z in paths:
  assert Q-G[x]==Q-G[y]=={z} and y in G[x] and x not in G[a] and y not in G[b]
  assert a in G[y] and b in G[x]
 def extend(g,T):
  g=list(g)
  for Q,a,b,x,y,z in paths:
   for v,p in [(x,a),(y,b)]:
    c=g[p] if Q==T else min(K-{g[i] for i in G[v] if i<v})
    assert c>=0 and c not in {g[i] for i in G[v] if i<v}
    g.append(c)
  g.extend([-1]*(len(G)-len(g)))
  for x,y,A,B in planes:shade(g,x,y,A,B)
  for j,v,e in leaves:g[j]=next(k for k in range(3) if k!=g[v] and k!=g[e])
  return g
 full=extend(d['full'],set())
 assert max(full)==4 and all(full[x]!=full[y] for x,y in edges)
 # A 4-colouring would force all P to have the same colour, then x and y both the colour of z.
 old=set();verified=set()
 oldtri=[Z for Z in tri if max(Z)<n]
 # Each new vertex has at most three old neighbours, so check the few actual old intersections.
 oldW=set(range(n))
 newN={tuple(sorted(G[x]&oldW)) for x in range(n,len(G))}
 assert max(map(len,newN))<=3
 newAll={c for U0 in newN for c in itertools.combinations(U0,3)}
 for r in d['witnesses']:
  T=frozenset(r['T']);B=set(r['B']);g=extend(r['g'],T)
  assert B<=com(T) and com(B)==T and {g[i] for i in B}==K
  assert all(g[x]!=g[y] or g[x]<0 for x,y in edges)
  assert all(len(B-tri[Z])>=len(set(Z)-T) for Z in oldtri)
  assert not any(c in newAll for c in itertools.combinations(sorted(B),3))
  old.add(T)
  if T in allQ:
   assert com(T)==B
   for Q,a,b,x,y,z in paths:
    if T==Q:assert g[a]==g[x] and g[b]==g[y] and g[a]!=g[b]
   verified.add(T)
 assert verified==allQ
 stats=[];contacts=[]
 for b in (1,2):
  paid=set();rows=collections.Counter()
  for T,P in tri.items():
   if len(P)<5 or 3-b in T or P&{0,b}:continue
   if all(x>=3 for x in T):continue
   if frozenset(T) not in old:
    assert all(com(B)!=set(T) for B in itertools.combinations(P,5)),(T,P)
    continue
   for i,j in itertools.permutations(range(5),2):
    if {f[x] for x in T if x>=3}<={i,j} and not any(f[x] in (i,j) for x in P):
     rows[i,j]+=1
     if (i in S)!=(j in S):paid.add(T)
  assert {str(k):v for k,v in rows.items()}==d['summary']['rows'][b-1]
  stats.append(sum(rows.values()));contacts.append(paid)
 slots=[]
 for Q in L:
  for U in itertools.combinations(com(Q)-{0},3):
   slots.append([not any(set(U)<=tri[T] for T in M) for M in contacts])
 out=[len(slots),*map(sum,zip(*slots)),sum(map(all,slots))]
 assert out==[4*len(L),3*len(L),3*len(L),2*len(L)]
 return dict(name=name+'-'+str(shift)+'-'+str(rich),planes=len(planes),contactsPerSwitch=205 if rich else 0,order=len(G),edges=len(edges),triangles=len(tri),small=sum(len(p)<5 for p in tri.values()),chi=5,extended=len(d['witnesses']),sums=stats,counts=out,rows=len(L),links=2*len(paths))
if __name__=='__main__':
 result=[]
 for i in [6,7]:
  for k in range(3):
   for rich in (False,True):
    result.append(model(i,k,rich));print(result[-1],flush=True)
 Path('collision.json').write_text(json.dumps(result,indent=2))
