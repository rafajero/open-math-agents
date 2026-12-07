from pathlib import Path
p=Path(__file__).resolve().parent
def read(r,n):return (p.parent/f'R241{r}'/(n+'.lean')).read_text()
def write(n,s):(p/(n+'.lean')).write_text(s)
def part(s,a,b):return s[s.index(a):s.index(b)]
s=read(55,'Orbit');start='import Cover\nimport CoreComplete\nopen Sumner.Round55\nnamespace Sumner.Round59\n'
s=start+'def unpack6 (v : Nat) := v/1048576%16 :: unpackKeys v\n'+part(s,'def Book.hit','def grow')+s[s.index('theorem readRows'):]
s=s.replace('Book.hit','hit6').replace('Book.covers','covers6').replace('bk.hit','hit6 bk').replace('bk.covers','covers6 bk').replace('map unpackKeys','map unpack6').replace('unpackKeys v=','unpack6 v=').replace(') 5 0',') 6 0').replace('keys.length=5','keys.length=6').replace('end Sumner.Round55','end Sumner.Round59')
write('SixOrbit',s)
s=read(55,'TreeRows');s=s[:s.index('namespace Sumner')].replace('import ReadMove','import SixOrbit')+'open Sumner.Round55\nnamespace Sumner.Round59\n'+s[s.index('private theorem sortEnum'):]
s=s.replace('Fin 5','Fin 6').replace('bk.covers','covers6 bk').replace('unpackKeys','unpack6').replace('end Sumner.Round55','end Sumner.Round59');write('SixLeafRows',s)
s=read(55,'Realize').replace('import TreeRows','import SixLeafRows').replace('namespace Sumner.Round55','open Sumner.Round55\nnamespace Sumner.Round59',1);s=s[:s.index('def leafTag')]+s[s.index('theorem realize'):];s=s.replace('Fin 5','Fin 6').replace('unpackKeys','unpack6').replace('rowGraph','sixGraph').replace('end Sumner.Round55','end Sumner.Round59');write('SixRealize',s)
s=read(55,'Cover');s=s[:s.index('namespace Sumner')].replace('import Realize','import SixRealize')+'open Sumner.Round55\nnamespace Sumner.Round59\n'+s[s.index('def IsRow'):];s=s.replace('Fin 5','Fin 6').replace('+5','+6').replace('=5','=6').replace('bk.covers','covers6 bk').replace('unpackKeys','unpack6').replace('rowGraph','sixGraph').replace('end Sumner.Round55','end Sumner.Round59');write('SixCover',s)
s=read(56,'RowPivot');s='import RowPivot\nimport SixRealize\n'+s[s.index('open '):s.index('namespace Sumner')]+ 'open Sumner.Round56 Sumner.Round55\nnamespace Sumner.Round59\n'+s[s.index('def vertex'):];s=s.replace('Cut.check','cut6').replace('Cut.sound','sound6').replace('c.check','cut6 c').replace('rowGraph','sixGraph').replace('Fin 5','Fin 6').replace('m+5','m+6').replace('range 5','range 6').replace('unpackKeys','unpack6').replace('2*m+8','20').replace('end Sumner.Round56','end Sumner.Round59');write('SixCut',s)
s=read(58,'Rows20');s='import TwoRoots\nimport SixCut\n'+s[s.index('open '):s.index('def alternatives')]
s=s.replace('namespace Sumner.Round58','open Sumner.Round58\nopen private highExists from SelectCore\nnamespace Sumner.Round59').replace('rowGraph 6','sixGraph 5').replace('c.check 6','cut6 c 5').replace('c.sound cert','sound6 cert').replace('Fin 6 ⊕ Fin 5','Fin 5 ⊕ Fin 6')
write('SixHost',s+'''def band : Nat → List Nat
  | 0 => [5,14]
  | 1 => [10,11,12,13,14]
  | 2 => [5,6,7,8,9]
  | _ => [6,7,8,9,10,11,12,13]
def useCuts (E : Edges) (v mode : Nat) (cs : List Cut) :=
  cs.all (fun c => cut6 c 5 E v c.right.h) &&
  (band mode).all (fun d => cs.any (fun c => decide (c.left.h+d<20 ∧ c.right.h≤d)))
theorem useRows {E v m cs} (ok : useCuts E v m cs=true) (pol : 2<m → InPolar E v) : AtFive E v := by
  intro V _ _ G _ sz t lo ex
  obtain ⟨checked,good⟩ := Bool.and_eq_true_iff.mp ok
  have total (x : V) : degreeS G true x+degreeS G false x=19 := by
    have h := degree_sum_finset t univ x (mem_univ _); rwa [card_univ,sz] at h
  have rg (x : V) : 5≤degreeS G true x ∧ degreeS G true x≤14 := by
    have a := lo x; change 5≤degreeS G true x ∧ 5≤degreeS G false x at a
    have := total x; omega
  have run (x : V) (mem : degreeS G true x ∈ band m) : Embeds (sixGraph 5 E v) G := by
    obtain ⟨c,hc,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp good _ mem)
    have hold := List.all_eq_true.mp checked _ hc
    apply atDegree (c:=c) (d:=degreeS G true x) _ G sz t x rfl
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hold).1,h⟩
  rcases m with _|m
  · by_contra no
    apply ex; intro x
    have hn : degreeS G true x≠5 := fun h => no (run x (by simp [h,band]))
    have hm : degreeS G true x≠14 := fun h => no (run x (by simp [h,band]))
    have := rg x; have := total x
    change 6≤degreeS G true x ∧ 6≤degreeS G false x; omega
  rcases m with _|m
  · obtain ⟨x,h⟩ := highExists (n:=11) (by decide) sz t true
    change 10≤degreeS G true x at h
    apply run x; have := rg x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega
  rcases m with _|m
  · obtain ⟨x,h⟩ := highExists (n:=11) (by decide) sz t false
    change 10≤degreeS G false x at h
    apply run x; have := rg x; have := total x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega
  by_cases h : Polar G
  · exact pol (by omega) G sz t h
  · unfold Polar at h; push_neg at h
    obtain ⟨x,l,r⟩ := h
    apply run x; have := rg x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega

structure Verified (E : Edges) where
  keys : Keys
  proof : ∀ v,keys.find v=some v → AtFive E v
def empty (E : Edges) : Verified E := ⟨.nil,by intro v h; simp [Keys.find] at h⟩
def insert {E} (v m : Nat) (cs : List Cut) (ok : useCuts E v m cs=true) (pol : 2<m → InPolar E v)
    (l r : Verified E) : Verified E := ⟨.node v l.keys r.keys,by
  intro j h
  simp only [Keys.find] at h
  split at h
  · rename_i eq; subst j; intro V _ _ G _ sz t lo ex; exact useRows ok pol G sz t lo ex
  · split at h
    · intro V _ _ G _ sz t lo ex; exact l.proof _ h G sz t lo ex
    · intro V _ _ G _ sz t lo ex; exact r.proof _ h G sz t lo ex⟩
end Sumner.Round59
''')
