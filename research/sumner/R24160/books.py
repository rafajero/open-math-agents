from screen60 import *
import re
from collections import defaultdict
from generate56 import graphs,body,decode
from rows56 import mkcut,desc,raw
from verify import freeze
from certificates import rule
from generate56 import rows as forests
from polar import lowhigh
from refine import tree
q=p.parent/'R24159'
def register_setup():
 src=(q/'emit.py').read_text()
 ctx=dict(p=q,rows=forests,graphs=graphs,raw=raw)
 # Reconstruct the reference numbers of the 273 already compiled extra bounds.
 env=dict(ctx,Counter=Counter,freeze=freeze,bound=bound,rule=rule,decode=decode,defaultdict=defaultdict,branches=branches,tree=tree,lowhigh=lowhigh,json=json)
 exec(src[src.index('base=len(rows)'):src.index("header=")],env)
 return env['reg']
reg=register_setup()
base=len(forests)
from hosts import bands
groups=defaultdict(list)
with (p/'labels.jsonl').open('w') as out:
 for e,k,a,old,full,bad,h,state in map(json.loads,open(p/'degrees.jsonl')):
  E=set(map(tuple,e));m=11-len(k)
  E.update((t//2,m+j) if t%2 else (m+j,t//2) for j,t in enumerate(k))
  mode=next(i for i,b in enumerate(bands) if set(b).isdisjoint(bad))
  need=set(bands[mode]);cs=[]
  while need:
   # Prefer a single cut admitting the largest number of remaining degrees.
   x=max(V,key=lambda x:sum(full[x][0]+d<20 and full[x][1]<=d for d in need))
   left,right=branches(x,V,E);l,r=map(reg,(left,right))
   hit={d for d in need if forests[l][2]+d<20 and forests[r][2]<=d};assert hit
   cs.append((x,l,r));need-=hit
  v=raw((0,e,k));groups[len(k),tuple(map(tuple,e))].append((v,mode,E,cs))
  print(json.dumps([len(k),e,k,v,mode,cs],separators=(',',':')),file=out)
def rename(text):return re.sub(r'\bB(\d+)\b',lambda m:'X'+m[1] if int(m[1])>=base else m[0],text)
header='open Digraph SumnerUniversalTournamentConjecture Sumner.Round54 Sumner.Round55 Sumner.Round56 Finset\nnamespace Sumner.Round60\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
(p/'FourForests.lean').write_text('import SixForests\n'+header+''.join(rename(body(i)) for i in range(base,len(forests)))+'end Sumner.Round60\n')
print('new forest bounds',len(forests)-base,flush=True)
indices={5:15,6:0}
for (n,e),xs in groups.items():
 i=indices[n];indices[n]+=1;tag=f'{i:02}'
 book=f'b{i}' if n==5 else f'Sumner.Round59.book{i}'
 name=f'Four{n}Book{tag}';bk=('Book' if n==5 else 'SixBook')+tag
 s='import '+bk+f'\nimport FourHost{n}\nimport FourForests\n'+header+f'open K{n}\n'
 ids={j for v,m,E,cs in xs for x,l,r in cs for j in (l,r)}
 s+=''.join(rename(desc(j)).replace('def F','private def F') for j in sorted(ids))
 def data(row):
  v,m,E,cs=row
  return f'{v} {m} ['+','.join(mkcut(set(V),E,x,l,r) for x,l,r in cs)+']'
 def ev(lines):
  if not lines:return '.nil'
  j=len(lines)//2;return f'(.node {data(lines[j])} {ev(lines[:j])} {ev(lines[j+1:])})'
 defs=[]
 def seg(lines):
  if len(lines)<=32:val=f'DataTree.sound (E:={book}.arcs) {ev(lines)} (by decide +kernel)'
  else:
   j=len(lines)//2;l=seg(lines[:j]);r=seg(lines[j+1:]);val=f'K{n}.insert {data(lines[j])} (by decide +kernel) {l} {r}'
  z=f'z{len(defs)}';defs.append(f'private def {z} : Verified {book}.arcs := {val}\n');return z
 root=seg(sorted(xs));s+=''.join(defs)+f'theorem rows{n}_{i} (v : Nat) (h : {book}.rows.find v=some v) : AtFour {book}.arcs v := by\n  intro V _ _ G _ sz t lo ex conn\n  exact {root}.proof v (show {root}.keys.find v=some v from h) G sz t lo ex conn\nend Sumner.Round60\n';(p/(name+'.lean')).write_text(s)
