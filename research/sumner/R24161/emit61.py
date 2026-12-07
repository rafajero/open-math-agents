from scan import *
def subnums(s,mp):return re.sub(r'(?<![\w.])\d+(?![\w.])',lambda m:str(mp.get(int(m[0]),m[0])),s)
def degree(n):
 N=2*n-2;s=(p.parent/'R24160/Intermediate20.lean').read_text().replace('Round60',f'Round61.N{n}')
 s=s[:s.index('def middle')]+s[s.index('theorem useful'):]
 a,b=s.split('theorem useful');a=subnums(a,{4:3,9:7,8:6,20:N,19:N-1,11:N-7});b=subnums(b,{4:3,8:6,20:N,19:N-1,15:N-4,14:N-5})
 (p/f'DegreeThree{n}.lean').write_text(a+'theorem useful'+b)
def host(n,k):
 N=2*n-2;tag=f'N{n}K{k}';r=p.parent/'R24160';s=(r/f'FourHost{k}.lean').read_text().replace('import Intermediate20',f'import DegreeThree{n}').replace('open Sumner.Round57 Sumner.Round60',f'open Sumner.Round57 Sumner.Round61.N{n}').replace(f'Round60.K{k}',f'Round61.{tag}').replace('AtFour','AtThree')
 s=s.replace('rowGraph 6',f'rowGraph {n-k}').replace('Cut.check c 6',f'Cut.check c {n-k}')
 s=s.replace('semi G 4','semi G 3').replace('semi G 5','semi G 4')
 a,b=s.split('def band');_,b=b.split('def useCuts');bands=[[3,N-4],list(range(n-1,N-3)),list(range(3,n-1)),list(range(6,N-4)),list(range(4,N-6))]
 s=a.replace('card V=20',f'card V={N}')+'def band : Nat → List Nat\n'+''.join(f'  | {i if i<4 else "_"} => {v}\n' for i,v in enumerate(bands))+'def useCuts'+b
 a,b=s.split('def useCuts');b=b.replace('<20',f'<{N}').replace('=19',f'={N-1}').replace('4≤degreeS','3≤degreeS').replace('x≤15',f'x≤{N-4}').replace('x≠4','x≠3').replace('x≠15',f'x≠{N-4}').replace('5≤degreeS','4≤degreeS').replace('(n:=11)',f'(n:={n})').replace('10≤degreeS',f'{n-1}≤degreeS')
 if n==10:
  z=(p.parent/'R24158/Rows20.lean').read_text();z=z[z.index('theorem atDegree'):z.index('theorem extraCut')].replace('check 6','check 5').replace('rowGraph 6','rowGraph 5').replace('=20','=18').replace('=19','=17')
  b=b.replace('Sumner.Round58.atDegree','atDegree');a+=z
 (p/f'ThreeHost{n}K{k}.lean').write_text(a+'def useCuts'+b)
def books(n):
 groups=defaultdict(list)
 for e,k,v,state,_,_,mode,bad,h,cs in map(json.loads,open(p/f'rows{n}.jsonl')):
  assert mode is not None
  m=n-len(k);E=set(map(tuple,e))|{(t//2,m+j) if t%2 else (m+j,t//2) for j,t in enumerate(k)}
  groups[len(k),tuple(map(tuple,e))].append((v,mode,E,cs))
 s=(p.parent/'R24160/books.py').read_text();s=s[s.index('indices='):];s=s.replace('indices={5:15','indices={5:'+str(0 if n==10 else 15)).replace("name=f'Four{n}Book{tag}'","name=f'Three{order}K{n}Book{tag}'").replace('FourHost{n}','ThreeHost{order}K{n}').replace('FourForests','ThreeForest{order}').replace("open K{n}","open N{order}K{n}").replace("K{n}.insert","N{order}K{n}.insert").replace('rows{n}_','rows{order}k{n}_').replace('AtFour','AtThree').replace('Round60','Round61')
 header='open Digraph SumnerUniversalTournamentConjecture Sumner.Round54 Sumner.Round55 Sumner.Round56 Finset\nnamespace Sumner.Round61\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
 def rename(t):return re.sub(r'\bB(\d+)\b',lambda m:('Y' if int(m[1])>=base else 'Sumner.Round60.X' if int(m[1])>=6014 else 'B')+m[1],t)
 (p/f'ThreeForest{n}.lean').write_text('import FourForests\n'+header+''.join(rename(body(i)) for i in range(base,len(rows)))+'end Sumner.Round61\n')
 exec(s,dict(globals(),order=n,groups=groups,V=set(range(n)),header=header,rename=rename))
if __name__=='__main__':
 n=int(sys.argv[1]);degree(n)
 for k in ([5] if n==10 else [5,6]):host(n,k)
 run(n);books(n)
