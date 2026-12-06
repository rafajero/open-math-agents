import ast,csv,sys,subprocess
from pathlib import Path
from itertools import combinations,product
root=Path(__file__).resolve().parent
rows=[r for r in csv.DictReader((root.parent/'621-1620/residuals.tsv').open(),delimiter='\t') if r['t']=='13']
results=[]
for row in rows:
    p=ast.literal_eval(row['(size,ports)'])
    a,b,*_=ast.literal_eval(row['cost_counts'])
    w=[max(1,2*s-2) for s,l in p]
    args=[str(len(p)),str(a),str(b),''.join(map(str,w)),''.join(str(l) for s,l in p)]
    answer=subprocess.check_output([sys.argv[1],*args],text=True).strip()
    print(row['index'],*args,answer,flush=True)
    results.append((row,p,answer))
if all(ans.startswith('PASS') for _,_,ans in results):
    tests=[]
    for row,p,answer in results:
        sets=[[sum(1<<v for v in comb) for comb in combinations(range(7),l)] for _,l in p]
        for masks in product(*sets):tests.append((int(row['index']),masks))
    with (root/'rounds.tsv').open('w') as out:
        print('round\tfirst_test\tlast_test\tfirst_profile\tlast_profile',file=out)
        for i in range(2000):
            lo=len(tests)*i//2000;hi=len(tests)*(i+1)//2000
            assert hi>lo
            print(1621+i,lo+1,hi,tests[lo][0],tests[hi-1][0],sep='\t',file=out)
