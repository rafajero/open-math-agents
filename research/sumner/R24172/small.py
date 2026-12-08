import itertools
from pathlib import Path
p=Path(__file__).resolve().parent
out=open(p/'Small.lean','w')
def say(s):print(s,file=out)
say('import Pack\nopen Finset Sumner68 Pack71\nnamespace Small72\nvariable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (T : Tour R)')
for name,n,h,E in [('path',3,3,[(0,1),(1,2)]),('mixed',4,5,[(0,1),(1,2),(1,3)]),('mixedRev',4,5,[(1,0),(2,1),(3,1)])]:
 say(f'''theorem {name} : BoundN R {n} {E} {h} := by
  intro S cap
  obtain ⟨f,fi,fs,_⟩ := emptyEdges R S {h} cap
  let D (x y : Fin {h}) := R (f x) (f y)
  have flip {{x y : Fin {h}}} (ne : x≠y) (no : ¬D x y) : D y x := (T.2 _ _ (fun e => ne (fi e.symm))).mpr no
  have done (c : Fin {n} → Fin {h}) (ci : ∀ i j,c i=c j → i=j) (ar : ∀ i j,(i,j)∈({E} : List (Fin {n} × Fin {n})) → D (c i) (c j)) : CopyN R S {n} {E} :=
    ⟨fun i => f (c i),fi.comp (fun {{_ _}} => ci _ _),fun _ => fs _,ar⟩''')
 opts=[(q,[(q[a],q[b]) for a,b in E]) for q in itertools.permutations(range(h),n)]
 def walk(known,indent):
  live=[(q,e) for q,e in opts if not any((b,a) in known for a,b in e)]
  q,e=min(live,key=lambda q:sum(a not in known for a in q[1]))
  missing=[ab for ab in e if ab not in known]
  if not missing:
   c='(fun i => match i.val with '+' '.join(f'| {j} => {v}' for j,v in enumerate(q[:-1]))+f' | _ => {q[-1]})'
   say(indent+f'apply done {c} (by decide)');say(indent+'intro i j mem');say(indent+'simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem')
   say(indent+'rcases mem with '+'|'.join(['mem']*len(E))+' <;> obtain ⟨rfl,rfl⟩ := mem')
   for a,b in e:say(indent+f'· exact e{a}{b}')
   return
  a,b=missing[0];say(indent+f'by_cases e{a}{b} : D {a} {b}');say(indent+'·');walk(known|{(a,b)},indent+'  ');say(indent+f'· have e{b}{a} : D {b} {a} := flip (by decide) e{a}{b}');walk(known|{(b,a)},indent+'  ')
 walk(set(),'  ');say(f'#print axioms {name}')
say('end Small72')
