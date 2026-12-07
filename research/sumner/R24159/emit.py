from refine import *
from polar import lowhigh
from certificates import rule
from generate56 import rows,graphs,body,decode
from rows56 import mkcut,desc,raw
import re
from collections import defaultdict
base=len(rows);ids={tuple():0}
from verify import freeze
ids={freeze(F):i for i,F,*_ in rows}
def reg(F):
 if F not in ids:
  h=bound(F);name,args,deps=rule(F,h);rs=[reg(x) for x in deps];i=len(rows);ids[F]=i;rows.append((i,F,h,name,args,rs));graphs.append(decode(F))
 return ids[F]
bands=[[5,14],list(range(10,15)),list(range(5,10)),list(range(6,14))]
group=defaultdict(list)
for a,k,c,b,kind,pair in map(json.loads,open(p/'cases.jsonl')):
 E=set(tree(a,k));V=set(range(11));c={int(d):x for d,x in c.items()}
 if kind=='residual':
  for x in range(11):
   A,B=branches(x,V,E);l,r=bound(A),bound(B)
   for d in range(max(5,r),min(15,20-l)):
    if d not in c:c[d]=[x,reg(A),reg(B)]
 m=next(i for i,s in enumerate(bands) if set(s)<=c.keys())
 cuts=list(dict.fromkeys(tuple(c[d]) for d in bands[m]))
 if m==3:
  x,y,F,order=lowhigh(E);pair=['pair',x,y,5,14,list(map(reg,F)),order]
 group[tuple(map(tuple,a))].append((raw((0,a,k)),m,cuts,k,pair))
header='open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56 Sumner.Round58\nnamespace Sumner.Round59\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option synthInstance.maxSize 2048\n'
(p/'SixForests.lean').write_text('import Forest179\nopen Digraph SumnerUniversalTournamentConjecture Sumner.Round54 Sumner.Round55 Finset\nnamespace Sumner.Round56\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'+''.join(body(i) for i in range(base,len(rows)))+'end Sumner.Round56\n')
print('new forests',len(rows)-base,flush=True)
src=(p.parent/'R24158/generate58.py').read_text()
from generate56 import pat,match
from verify import components
exec(src[src.index('def boolstr'):src.index('for i in range(15,64):')].replace('6+j','5+j').replace('Fin 6 ⊕ Fin 5','Fin 5 ⊕ Fin 6').replace('in range(6)','in range(5)').replace('range(6,11)','range(5,11)').replace('b{i}.arcs','(coreArcs {i})').replace('exact finish','exact Sumner.Round59.finish'))
S=(p.parent/'R24155/Sections.lean').read_text().replace('import Orbit','import SixOrbit\nopen Sumner.Round55').replace('namespace Sumner.Round55','namespace Sumner.Round59').replace('end Sumner.Round55','end Sumner.Round59').replace(' 3 b',' 4 b').replace('bk.hit','hit6 bk').replace('bk.covers','covers6 bk');(p/'SixHeads.lean').write_text(S)
def leanlist(xs):return '['+','.join(map(str,xs))+']'
def keys(xs):
 if not xs:return '.nil'
 j=len(xs)//2
 return f'(.node {xs[j][0]} {keys(xs[:j])} {keys(xs[j+1:])})'
for i,(a,lines) in enumerate(group.items()):
 src=(p.parent/f'R24155/Book{i:02}.lean').read_text();old=re.search(r'def b\d+ : Book := ⟨(.*?)\],\[',src)[1]+']'
 assert old=='['+','.join('(%s,%s)'%e for e in a)+']'
 xs=sorted(lines);tag=f'{i:02}'
 s=f'import Book{tag}\nimport SixHeads\n'+header.replace(' Sumner.Round56 Sumner.Round58','')+f'def book{i} : Book := ⟨coreArcs {i},b{i}.moves,{keys(xs)}⟩\n'
 for j in range(10):s+=f'private theorem head{j} : headOK book{i} 5 {j}=true := by decide +kernel\n'
 s+=f'theorem cover{i} : covers6 book{i} 5=true := by\n  apply ofHeads (by decide +kernel)\n  intro j\n  fin_cases j\n'+''.join(f'  · exact head{j}\n' for j in range(10))+'end Sumner.Round59\n'
 (p/f'SixBook{tag}.lean').write_text(s)
 hard=[(v,k,pair) for v,m,c,k,pair in xs if m==3]
 s=f'import SixBatch\nimport SixForests\nimport SixBook{tag}\n'+header
 refs={j for _,_,cs,_,_ in xs for _,l,r in cs for j in (l,r)}
 s+=''.join(desc(j).replace('def F','private def F') for j in sorted(refs))
 for v,k,pc in hard:s+=f'private theorem arc{v} : Sumner.Round59.InPolar (coreArcs {i}) {v} := by\n'+pair(a,k,pc,v,i)
 s+='private def hard := '+leanlist([v for v,*_ in hard])+' ++ ([] : List Nat)\n'
 s+=f'private theorem pol (j : Nat) (h : j∈hard) : Sumner.Round59.InPolar (coreArcs {i}) j := by\n  simp only [hard,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h\n'
 if hard:s+='  rcases h with '+'|'.join('rfl' for _ in hard)+'\n'+''.join(f'  · intro V _ _ G _ sz t hp; exact arc{v} G sz t hp\n' for v,*_ in hard)
 def data(row):
  v,m,cs,k,pc=row;E=set(tree(a,k))
  return str(v)+' '+str(m)+' '+leanlist(mkcut(set(range(11)),E,x,l,r) for x,l,r in cs)
 def ev(lines):
  if not lines:return '.nil'
  j=len(lines)//2
  return f'(.node {data(lines[j])} {ev(lines[:j])} {ev(lines[j+1:])})'
 defs=[]
 def seg(lines):
  if len(lines)<=28:val=f'DataTree.sound (E:=coreArcs {i}) (hard:=hard) {ev(lines)} (by decide +kernel) pol'
  else:
   j=len(lines)//2;l=seg(lines[:j]);r=seg(lines[j+1:]);v,m,*_=lines[j];hyp='(by omega)' if m<3 else f'(fun _ => by intro V _ _ G _ sz t hp; exact arc{v} G sz t hp)'
   if m<3:hyp='(fun h => by omega)'
   val=f'insert {data(lines[j])} (by decide +kernel) {hyp} {l} {r}'
  name=f'z{len(defs)}';defs.append(f'private def {name} : Verified (coreArcs {i}) := {val}\n');return name
 root=seg(xs)
 s+=''.join(defs)+f'theorem rows{i} (v : Nat) (h : book{i}.rows.find v=some v) : Sumner.Round59.AtFive book{i}.arcs v := by\n  intro V _ _ G _ sz t lo ex\n  exact {root}.proof v (show {root}.keys.find v=some v from h) G sz t lo ex\nend Sumner.Round59\n'
 (p/f'SixRows{tag}.lean').write_text(s)
with (p/'final.jsonl').open('w') as out:
 for i,(arcs,rs) in enumerate(group.items()):
  for v,m,c,k,pair_cert in rs:
   print(json.dumps([i,v,arcs,k,m,c,pair_cert],separators=(',',':')),file=out)
