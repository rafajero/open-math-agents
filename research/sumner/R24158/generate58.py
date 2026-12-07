"""Emit certificates and book aggregation against the archived R24156 tables."""
from search import *
from rows56 import desc,mkcut
import re
from collections import defaultdict
from generate56 import rows
books=list(dict.fromkeys((n,tuple(map(tuple,e))) for n,e,k,w in records('pivots.jsonl')))
idx={e:i for i,(n,e) in enumerate(books) if n==11}
hard=defaultdict(list)
for arcs,k,c in json.loads((p/'certs.json').read_text()):
 i=idx[tuple(map(tuple,arcs))]; v=raw((0,arcs,k));hard[i].append((v,arcs,k,c))
def boolstr(b):return 'true' if b else 'false'
def inj(s):return '(Sum.inl '+s+')'
def pair(arcs,k,c,v,i):
 _,x,y,_,_,refs,order=c;V=set(range(11));E=set(map(tuple,arcs))
 for j,t in enumerate(k):E.add((t//2,6+j) if t%2 else (6+j,t//2))
 S=[set() for _ in range(4)]
 for group in components(V-{x,y},{e for e in E if not {x,y}.intersection(e)}):
  a=next(2*int(z==y)+int(u==z) for u,w in E for z in (x,y) if z in (u,w) and group.intersection((u,w)))
  S[a]|=group
 lines=['  intro V _ _ G _ sz tour pol','  obtain ⟨x,y,dx,dy,arc⟩ := bridge G sz tour pol','  have p0 := base arc (fun eq => tour.1 _ (eq ▸ arc))']
 mp={x:'false',y:'true'};low='false';high='true';src='Bool';last=0;D='rootGraph'
 for a in order:
  if not S[a]:continue
  ref=refs[a];bits=pat(graphs[ref][1]);n=len(S[a]);m=match(S[a],{e for e in E if e[0] in S[a] and e[1] in S[a]},ref);side=boolstr(a>=2);out=boolstr(a%2);j=last+1
  lines+= [f'  obtain ⟨p{j}⟩ := extend (k:={n}) (bits:={bits}) p{last} sz tour dx dy arc {side} {out} B{ref} (by decide)']
  mp={w:inj(z) for w,z in mp.items()};mp.update({w:f'(Sum.inr {z})' for w,z in m.items()})
  D=f'(attach {D} (graph {n} {bits}) (center {low} {high} {side}) {out})';low=inj(low);high=inj(high);src=f'({src} ⊕ Fin {n})';last=j
 lines+=[f'  let f : Fin 6 ⊕ Fin 5 → {src} := Sum.elim !['+','.join(mp[j] for j in range(6))+'] !['+','.join(mp[j] for j in range(6,11))+']',
         f'  exact finish (D:={D}) (E:=b{i}.arcs) (v:={v}) f (by decide +kernel) (by decide +kernel) p{last}']
 return '\n'.join(lines)+'\n'
for i in range(15,64):
 rs=hard[i];tag=f'{i:02}';refs=set()
 for _,_,_,c in rs:refs.update(c[2:4] if c[0]=='one' else c[5])
 text=f'import Rows20\nimport Table{tag}\n'+(f'import Forest{max(refs)//32:03}\n' if refs else '')+'open Digraph SumnerUniversalTournamentConjecture Sumner.Round55 Sumner.Round56\nnamespace Sumner.Round58\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
 if i==40:text+='set_option synthInstance.maxSize 2048\n'
 for a in sorted(refs):text+=desc(a).replace('def F','private def H')
 for v,E,k,c in rs:
  text+=f'private theorem r{v} : InPolar b{i}.arcs {v} := by\n'
  if c[0]=='pair':text+=pair(E,k,c,v,i)
  else:
   _,x,l,r,d=c;edges=set(map(tuple,E))
   for j,t in enumerate(k):edges.add((t//2,6+j) if t%2 else (6+j,t//2))
   ct=mkcut(set(range(11)),edges,x,l,r).replace('F','H')
   text+=f'  apply extraCut {ct} {boolstr(d==14)}\n  decide +kernel\n'
 text+=f'private def additional := ['+','.join(str(v) for v,*_ in rs)+'] ++ ([] : List Nat)\n'
 text+='private theorem extra (j : Nat) (h : j∈additional) : InPolar b'+str(i)+'.arcs j := by\n  simp only [additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h\n'
 if rs:
  text+='  rcases h with '+'|'.join('rfl' for _ in rs)+'\n  intro V _ _ G _ sz t pol <;> first\n' if len(rs)==1 else '  rcases h with '+'|'.join('rfl' for _ in rs)+'\n'
  if len(rs)==1:text=text.replace('  intro V _ _ G _ sz t pol <;> first\n','')
  for v,*_ in rs:text+=f'  · intro V _ _ G _ sz t pol; exact r{v} G sz t pol\n'
 else:text=text.replace('additional,List.append_nil,List.mem_cons,List.not_mem_nil,or_false','additional,List.append_nil,List.not_mem_nil')
 if i<54: ex='ev';cert='checked';ks=f'b{i}.rows';text+=f'open private ev checked from Table{tag}\n'
 else:
  root=re.search(r'Evidence.sound (part\d+)\.evidence',(p.parent/'R24156'/f'Table{tag}.lean').read_text())[1]
  ex=root+'.evidence';cert=root+'.checked';ks=root+'.keys';text+=f'open private {root} from Table{tag}\n'
 text+=f'private theorem checked20 : check20 additional {ex} {ks}=true := by decide +kernel\ntheorem rowBook{i} (v : Nat) (hit : b{i}.rows.find v=some v) : AtFive b{i}.arcs v := by\n  intro V _ _ G _ sz t lo ex\n  exact entire {ex} {cert} checked20 (fun j hj => by intro U _ _ H _ s q pol; exact extra j hj H s q pol) (show {ks}.find v=some v from hit) G sz t lo ex\nend Sumner.Round58\n'
 (p/f'ExactBook{tag}.lean').write_text(text)
print('rows per book',[(i,len(a),sum(r[3][0]=='pair' for r in a)) for i,a in hard.items() if a])
