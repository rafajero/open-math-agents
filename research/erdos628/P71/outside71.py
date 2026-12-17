"""Check all possible h-colour carriers at once in P68 controls and the P69 extension."""
from pathlib import Path
import sys,itertools,json
from collections import Counter
root=Path(sys.argv[1] if len(sys.argv)>1 else '../P68')
sys.path.insert(0,str(root.absolute()))
from independent import cases
def common(G,T):return set.intersection(*(G[v] for v in T))
def audit(name,build,args,extend=False):
 G,f,L,*_=build(*args)
 old=json.loads((root/(name+'.json')).read_text())
 full=old['full']
 if extend:
  for Q in L:
   for x,y in itertools.combinations(sorted(common(G,Q)),2):
    i=len(G);G.extend([{x,i+1},{i,y}]);G[x].add(i);G[y].add(i+1)
    for palette in (f,full):
     c=min({0,1,2,3}-{palette[x]});d=min({0,1,2,3}-{c,palette[y]})
     if type(palette)==dict:palette[i]=c;palette[i+1]=d
     else:palette.extend([c,d])
  name='augmented'
 W=set(range(len(G)));L=list(map(set,L))
 assert max(full)==3 and all(full[x]!=full[y] and (min(x,y)<3 or f[x]!=f[y]) for x in W for y in G[x])
 assert all({f[x] for x in Q}=={0,1,2} for Q in L)
 rows=[];sets=[]
 for Q in L:
  P=common(G,Q)
  assert len(P)>=5 and P&{0,1,2}=={0},(name,len(P))
  sets.append(P-{0})
  for E in [{0}|set(e) for k in range(len(P)-4) for e in itertools.combinations(sorted(P-{0}),k)]:
   R=W-Q-P;Y=R&set.union(*(G[v] for v in E));X=R-Y
   def forced(order):
    m={x:next(z for z in order if z not in G[x]) for x in R}
    H={y for y in Y if Q-G[y]<={m[x] for x in X&G[y]}}
    # Independently extend names to avoid all avoidable conflicts.
    for y in Y-H:m[y]=min((Q-G[y])-{m[x] for x in X&G[y]})
    assert all(m[v] in Q-G[v] for v in R)
    assert {y for y in Y if any(m[x]==m[y] for x in X&G[y])}==H
    return sorted(H)
   c,ordr,H=min((len(H),list(order),H) for order in itertools.permutations(sorted(Q)) for H in [forced(order)])
   assert c<4,(name,Q,E,c)
   rows.append([sorted(Q),sorted(E),ordr,H])
 assert all(a.isdisjoint(b) for v in [L,sets] for a,b in itertools.combinations(v,2))
 # Each exterior domain has four private points. Every chosen pair of rows is disjoint.
 n=len(L);u=sum(map(len,sets));required=3*n*(n-1)
 return dict(name=name,order=len(G),chi=4,rows=n,unavoidable_hist=dict(Counter(len(r[-1]) for r in rows)),
             union=u,required=required,slack=4*n*(n-1)-required,checks=rows)
if __name__=='__main__':
 out=[audit(*v) for v in cases]+[audit(*cases[-1],True)]
 for r in out:print(r['name'],r['rows'],r['unavoidable_hist'],r['slack'])
 Path('outer.json').write_text(json.dumps(out,indent=2))
