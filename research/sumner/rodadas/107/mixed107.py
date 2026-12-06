"""Exact orientation test for transferable quartets on the selected positive types."""
from itertools import combinations
from functools import reduce
from operator import and_
from census107 import mask
from seven101 import rows
from pathlib import Path
import ctypes as C
import sys

def allof(terms):
    terms=list(terms)
    if 'false' in terms:return 'false'
    terms=[x for x in terms if x!='true']
    return ('(and '+' '.join(terms)+')') if terms else 'true'
def anyof(terms):
    terms=list(terms)
    if 'true' in terms:return 'true'
    terms=[x for x in terms if x!='false']
    return ('(or '+' '.join(terms)+')') if terms else 'false'
def variables(g):return [(i,j) for i,j in combinations(range(len(g)),2)]
def constraints(g):
    names={pair:f'b{i}' for i,pair in enumerate(variables(g))}
    def arc(a,b):
        if a<7 and b<7:return (rows[a]>>b)&1
        if a>=7 and b<7:return (g[a-7]>>b)&1
        if a<7:return 1-((g[b-7]>>a)&1)
        i,j=a-7,b-7
        name=names[min(i,j),max(i,j)]
        return name if i<j else '(not '+name+')'
    lines=[f'(declare-const {s} Bool)' for s in names.values()]
    for z in combinations(range(7+len(g)),4):
        if z[1]>=7:continue
        bad=[]
        for a in range(7+len(g)):
            if a in z:continue
            vals=[arc(a,b) for b in z]
            ones=vals.count(1); free=[v for v in vals if isinstance(v,str)]
            if ones>=2:continue
            if ones+len(free)<2:bad=['true'];break
            # Fewer than 2-ones true variable arcs, equivalently every subset
            # of that many arcs contains at least one false arc.
            bad.append(allof(anyof('(not '+b+')' for b in bits) for bits in combinations(free,2-ones)))
        formula=anyof(bad)
        if formula!='true':lines.append('(assert '+formula+')')
    return '\n'.join(lines)
def solver(program):
    z=C.CDLL('libz3.so.4')
    for name,args,ret in [('Z3_mk_config',[],C.c_void_p),('Z3_mk_context',[C.c_void_p],C.c_void_p),
        ('Z3_eval_smtlib2_string',[C.c_void_p,C.c_char_p],C.c_char_p),('Z3_del_context',[C.c_void_p],None),('Z3_del_config',[C.c_void_p],None)]:
        f=getattr(z,name);f.argtypes=args;f.restype=ret
    cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg)
    def ev(s):return z.Z3_eval_smtlib2_string(ctx,s.encode()).decode()
    ans=ev(program+'\n(check-sat)')
    assert ans.strip() in ('sat','unsat'),ans
    vals=ev('(get-model)') if ans.strip()=='sat' else ''
    z.Z3_del_context(ctx);z.Z3_del_config(cfg)
    return ans.strip(),vals
def main(folder):
    import re
    for t in range(9,12):
        tally={}
        for l in list((folder/f't{t}.tsv').open())[1:]:
            g=tuple(map(int,l.split()[0].split(',')))
            if any(reduce(and_,xs).bit_count()>=4 for xs in combinations(g,t-7)):continue
            ans,vals=solver(constraints(g))
            tally[ans]=tally.get(ans,0)+1
            if ans=='sat':
                bits={int(i):b=='true' for i,b in re.findall(r'define-fun b(\d+) \(\) Bool\s+(true|false)',vals)}
                orientation=sum(1<<i for i,x in bits.items() if x)
                r=[rows[i]|mask(7+w for w,s in enumerate(g) if not s>>i&1) for i in range(7)]+list(g)
                for i,(a,b) in enumerate(variables(g)):
                    x,y=(a,b) if orientation>>i&1 else (b,a)
                    r[7+x]|=1<<(7+y)
                assert not any(all(x in z or (rr&mask(z)).bit_count()>=2 for x,rr in enumerate(r))
                               for z in combinations(range(7+t),4) if z[1]<7)
                print('mixed failure',t,g,orientation,flush=True)
        print('orientations admitting no transferable quartet: host classes',t,tally,flush=True)
def replay(folder):
    from itertools import combinations
    from collections import Counter
    known={}
    for t in range(8,12):
        with (folder/f't{t}.tsv').open() as f:
            next(f)
            known[t]={tuple(map(int,line.split()[0].split(','))) for line in f}
    counts=Counter();full=Counter()
    data=Path(__file__).with_name('orientations.tsv')
    for line in data.read_text().splitlines()[1:]:
        t,gs,ori=line.split();t=int(t);g=tuple(map(int,gs.split(',')));ori=int(ori)
        assert g in known[t]
        r=[rows[i]|mask(7+w for w,s in enumerate(g) if not s>>i&1) for i in range(7)]+list(g)
        for j,(x,y) in enumerate(variables(g)):
            a,b=(x,y) if ori>>j&1 else (y,x)
            r[7+a]|=1<<(7+b)
        good=[z for z in combinations(range(7+t),4) if all(x in z or (rr&mask(z)).bit_count()>=2 for x,rr in enumerate(r))]
        assert all(z[1]>=7 for z in good)
        counts[t]+=1;full[t]+=not good
    print('direct matrix checks (t, no transferable quartet, no quartet at all)',
          [(t, counts[t],full[t]) for t in sorted(counts)])
if __name__=='__main__':
    folder=Path(sys.argv[1])
    if len(sys.argv)>2 and sys.argv[2]=='--discover':main(folder)
    else:replay(folder)
