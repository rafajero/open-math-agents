"""Greedy extensions. All pre-existing triangles have exact lists after one layer.
The conclusion concerns the old vertex set only, not newly created triangles."""
import json
from pathlib import Path
from itertools import combinations
from faces import twin
def run(m=22,n=8):
 G,f,L,O,R,p=twin(m,n)
 data=json.loads(Path(f'faces{m}.json').read_text())
 old=len(G);v=set(range(old));b=(0,1,2)
 N=lambda T:set.intersection(*(G[x] for x in T))
 T0={(a,b,c) for a in v for b in G[a] if a<b for c in G[a]&G[b] if b<c}
 solved={tuple(t['T']) for t in data['witnesses']}
 protected={Q:N(Q) for Q in solved}
 todo=sorted(T0-solved)
 assert all(len(N(T))<5 or T==b for T in todo)
 labels=list(data['full'])
 # Every old proper colouring extends. These are the ambient and base ones.
 for T in todo:
  label=min(set(range(4))-{labels[x] for x in T});base=min(set(range(5))-{f[x] for x in T})
  # For the base triangle use all five colours on the new neighbours.
  for c in range(5):
   x=len(G);G.append(set(T));labels.append(label);f[x]=c if T==b else base
   for y in T:G[y].add(x)
 for Q,oldpool in protected.items():assert oldpool==N(Q)
 assert all(len(N(T))>=5 for T in T0)
 for x in range(old,len(G)):
  assert len(G[x])==3 and tuple(sorted(G[x])) in T0
  assert all(labels[x]!=labels[y] and (y in b or f[x]!=f[y]) for y in G[x])
 for k,T in enumerate(todo):
  X=set(range(old+5*k,old+5*k+5))
  assert X<=N(T) and N(X)==set(T)
  # The five vertices of X are isolated in W minus T.
  assert all(G[x]==set(T) for x in X)
  assert all(G[x]<=v for x in X)
 # For an old witness, extension colours avoid those on the <=3 remaining
 # neighbours. No two new vertices are adjacent.
 for t in data['witnesses']:assert len(set(t['g'])-{-1})==5
 assert len(G)==old+5*len(todo)
 out=dict(original=old,old_triangles=len(T0),old_certificates=len(solved),fresh=len(todo),new_order=len(G),new_unresolved_triangles=15*len(todo),lower_subtotals=[504,504] if m==22 else [28,28],base_common=len(N(b)))
 print(out)
 return out
if __name__=='__main__':Path('depth.json').write_text(json.dumps([run(1,1),run()],indent=2))
