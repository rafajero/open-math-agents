from pathlib import Path
import re,json,hashlib
p=Path(__file__).resolve().parent
s='import OrderElevenResidual\nopen Sumner.Round59\n';index={}
for f in sorted([*p.glob('Six*.lean'),*p.glob('OrderEleven*.lean')]):
 if f.stem=='SixAudit':continue
 ns='Sumner.Round56' if f.stem=='SixForests' else 'Sumner.Round59'
 for n in re.findall(r'^theorem ([\w.]+)',f.read_text(),re.M):
  q=ns+'.'+n;index[q]=f.name;s+='#print axioms '+q+'\n'
 names=re.findall(r'^private theorem (arc\d+)',f.read_text(),re.M)
 if names:s+='section\nopen private '+' '.join(names)+' from '+f.stem+'\n'+''.join('#print axioms '+n+'\n' for n in names)+'end\n'
 for n in names:index['_private.'+f.stem+'.0.'+ns+'.'+n]=f.name
(p/'SixAudit.lean').write_text(s)
(p/'audit-index.json').write_text(json.dumps(index))
(p/'generated.sha256').write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.name+'\n' for f in sorted(p.glob('*.lean'))))
