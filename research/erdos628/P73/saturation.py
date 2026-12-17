"""P73. Rebuild P72 planes, check every tip and count actual common extensions."""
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

 assert len(G)==58159 and len(planes)==220
 checks=[];safe=[];flags=[];rots=[];empty=[];line=[];masks=[]
 for a,b,A,B in planes:
  R=set(A+B);side=(G[a]^G[b])-{a,b}
  rows={v:[(frozenset((v,y,e)),y,e) for y in G[v]&side for e in (a,b) if y in G[e]] for v in R}
  assert all(len(rows[v])==5 for v in R-{A[0],B[0]})
  for u in R:
   C=[r for v in R-{u} for r in rows[v]]
   D={T:com(T) for T,y,e in C}
   assert len(D)==len(C)
   checks.append(len(C));safe.append(sum(u not in H for H in D.values()))
   empty.append(sum(not H for H in D.values()))
   flags.append(sum(len(H-{u}) for H in D.values()))
   rots.append(len({(T-{e})|{z} for T,y,e in C for z in D[T]-{u}}))
   masks.append(sum(len(H)>=5 for H in D.values()))
  for v in R-{A[0],B[0]}:
   for e in (a,b):
    Z=com((e,v));line.append(len(Z))
    assert len(Z) in (8,9)
 assert len(checks)==9240 and all(x<574 for x in checks) and min(empty)>=205
 def span(L):return [min(L),max(L)]
 return dict(shift=shift,vertices=len(G),switches=len(planes),tips=len(checks),C=span(checks),N=span(safe),no_extension=span(empty),five_or_more=span(masks),all_flags=span(flags),all_rotations=span(rots),secondary_edges=len(line),secondary_sizes=span(line))
results=[model(7,k,True) for k in range(3)]
print(results)
Path('saturation.json').write_text(json.dumps(results,indent=2))
