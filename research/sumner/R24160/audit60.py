from pathlib import Path
import hashlib, re, json
p=Path(__file__).resolve().parent
files=sorted([p/'Intermediate20.lean',*p.glob('Four*.lean')])
index={}
for f in files:
 s=f.read_text()
 ns=re.search(r'^namespace ([\w.]+)',s,re.M)[1]
 for n in re.findall(r'^theorem ([\w.]+)',s,re.M): index[ns+'.'+n]=f.name
(p/'Audit60.lean').write_text('import FourResidual60\n'+''.join('#print axioms '+n+'\n' for n in index))
(p/'audit-index.json').write_text(json.dumps(index))
(p/'generated.sha256').write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.name+'\n' for f in [*files,p/'Audit60.lean']))
print(len(index))
