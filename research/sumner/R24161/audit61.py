from pathlib import Path
import hashlib, re, json
p=Path(__file__).resolve().parent
files=sorted([*p.glob('DegreeThree*.lean'),*p.glob('Three*.lean')])
index={}
for f in files:
 s=f.read_text()
 if not re.search(r'^theorem ',s,re.M): continue
 ns=re.search(r'^namespace ([\w.]+)',s,re.M)[1]
 for n in re.findall(r'^theorem ([\w.]+)',s,re.M): index[ns+'.'+n]=f.name
(p/'Audit61.lean').write_text('import ThreeResidualBoth\n'+''.join('#print axioms '+n+'\n' for n in index))
(p/'audit-index.json').write_text(json.dumps(index))
(p/'generated.sha256').write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.name+'\n' for f in [*files,p/'Audit61.lean']))
print(len(index))
