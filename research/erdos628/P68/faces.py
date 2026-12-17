"""P68. Add witnesses on all four faces for each triple contact."""
from test68 import *
def twin(m,extra):
 G=[];f={};L=[];O=[];R=[];prom={1:set(),2:set()}
 def add(c,*ns):
  x=len(G);G.append(set(ns));f[x]=c
  for y in ns:G[y].add(x)
  return x
 h=add(-1);b=add(-1,h);u=add(-1,h,b)
 for r in range(m):
  i,j,k=[(r+l)%3 for l in range(3)]
  s=3+((r//3)%2);t=7-s
  y=add(i,h,b,u);w=add(j,h,b,y);q=add(k,h,u,y,w)
  Q=(y,w,q);L.append(Q)
  pair=[add(s,b,u,*Q) for _ in range(2)]
  rem=[add(s,a,*Q) for a in (b,u)]
  R.append((Q,pair+rem))
  for a,tip,res,opp in ((b,w,rem[0],k),(u,q,rem[1],j)):
   X=pair+[res]
   for l,v in enumerate((y,tip)):
    Z=[add(t,a,v,*X) for _ in range(int(l==0 or r<extra))]
    for z in Z:
     T=(a,v,z);prom[a].add(T)
     for _ in range(2):add(opp,*T)
     for x in X:
      U=(a,x,z);prom[a].add(U)
      for _ in range(4):add(opp,*U)
      for _ in range(4):add(opp,x,v,z)
    for x in X:
     T=(a,v,x);prom[a].add(T)
     for _ in range(max(1,5-len(set.intersection(*(G[e] for e in T))))):add(opp,*T)
 for r in range(m):
  y=add(0,b);w=add(1,b,y);q=add(2,b,y,w)
  Q=(y,w,q);O.append(Q)
  for _ in range(4):add(3,*Q)
 return G,f,L,O,R,prom
def run2(name,m,extra):
 G,f,L,O,R,prom=twin(m,extra)
 W=set(range(len(G)));S={0,1,2};D=W-{0,1,2}
 C=lambda T:set.intersection(*(G[x] for x in T))
 assert all(f[x] in range(5) and all(f[x]!=f[y] for y in G[x]&D) for x in D)
 assert all({f[x] for x in Q}==S and C(Q)&{0,1,2}=={a} for a,qs in [(0,L),(1,O)] for Q in qs)
 tri={(x,y,z):C((x,y,z)) for x in W for y in G[x] if x<y for z in G[x]&G[y] if y<z}
 assert max(len(G[x]&A) for A in tri.values() for x in A)==0
 full=solve(G,(),(),4);upper=4
 if full is None:full=solve(G,(),(),5);upper=5
 assert full
 domains={a:{(i,j):{3-a}|{x for x in D if f[x] not in (i,j)} for i,j in permutations(range(5),2)} for a in (1,2)}
 opposite={tuple(sorted((x,y,z))) for a in (1,2) for T in prom[a] for y in T if f[y] in S for z in T if f[z] in {3,4} for x in C(T) if any(x in X for Q,X in R)}
 assert len(opposite)==6*(m+extra),len(opposite)
 assert all(len(C(T))==5 for T in opposite)
 rows={1:Counter(),2:Counter()};seen={1:set(),2:set()};slots=Counter();witnesses=[]
 for T,pool in tri.items():
  if len(pool)<5:continue
  relevant=T in L or T in O or T in opposite
  pay=[(a,p) for a,Zs in domains.items() for p,Z in Zs.items() if Z.isdisjoint(T) and pool<=Z]
  if not relevant and not pay:continue
  if relevant:assert len(pool)==5
  g=None
  for B in combinations(sorted(pool),5):
   if C(B)!=set(T):continue
   g=solve(G,T,B)
   if g:break
  if not g:
   assert not relevant and all(T not in prom[a] for a in (1,2)),(T,pool,pay)
   continue
  witnesses.append(dict(T=T,B=B,g=g))
  if T in L:
   assert 0 in B
   slots.update(combinations(B[1:],3))
  for a,p in pay:seen[a].add(T);rows[a][p]+=1
 assert seen==prom
 def touch(a,A):
  return {(f[y],f[z]) for T in seen[a] if set(A)<=tri[T] for y in T if f[y] in S for z in T if f[z] in {3,4}}
 hist=Counter((len(touch(1,A)),len(touch(2,A))) for A in slots)
 assert hist==Counter({(0,0):2*m,(2,0):extra,(0,2):extra,(1,0):m-extra,(0,1):m-extra}) and max(slots.values())==1
 assert all(sum(c.values())==2*(10*m+4*extra) for c in rows.values())
 if m>=6:assert all(len(c)==14 for c in rows.values())
 for Q,X in R:
  for a in [1,2]:
   for y in Q:
    if a in G[y]:
     for x in X:
      if a in G[x]:assert (a,y,x) in seen[a] and C((a,y,x)).isdisjoint(C(Q))
 U=set.union(*(C(Q)-{0} for Q in L))
 out=dict(name=name,n=len(W),edges=sum(map(len,G))//2,chi_at_most=upper,omega=4,triangles=len(tri),empty_small=sum(len(pool)<5 for pool in tri.values()),chosen=len(L),other=len(O),U=len(U),tested=sum(1 for _ in combinations(U,3)),contact_histogram={str(k):v for k,v in hist.items()},exact_total=sum(slots.values()),subtotal=[sum(rows[a].values()) for a in (1,2)],rows=[{str(x):n for x,n in sorted(rows[a].items())} for a in (1,2)],charged_triangles=[len(seen[a]) for a in (1,2)],opposite_faces=len(opposite),rotated_checked=12*m,verified_colourings=len(witnesses))
 print(out,flush=True)
 Path(name+'.json').write_text(json.dumps(dict(summary=out,full=full,base=f,witnesses=witnesses,slots=[(x,n) for x,n in slots.items()]),sort_keys=True,separators=(',',':')))
 return out
if __name__=='__main__':
 out=[run2('faces1',1,1),run2('faces22',22,8)]
 Path('faces.json').write_text(json.dumps(out,indent=2))
