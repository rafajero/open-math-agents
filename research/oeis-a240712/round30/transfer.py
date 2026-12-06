"""R30. Compare identical catalogues, changing only the right-side double-hit credit."""
from collections import Counter
from itertools import islice
from math import isqrt
from pathlib import Path
import csv

OUT=Path(__file__).resolve().parent
LIMIT=54040
P=bytearray([1])*(LIMIT+1)
P[:2]=bytes(2)
factors=[[] for _ in range(LIMIT+1)]
for p in range(2,isqrt(LIMIT)+1):
    if P[p]:
        for x in range(p*p,LIMIT+1,p):
            P[x]=0
            factors[x].append(p)
A=[a for a in range(2,LIMIT-6) if P[a] and P[a+6]]
SEEDS=(0,2)
METHODS=('short','seeds','step','jump','full')

def rough(x,y):
    return x>=2 and (not factors[x] or factors[x][0]>y)

def cutoff(n):
    y=1
    while (y+1)**3<=2*n+18:y+=1
    return y

def center(k):
    for a in A:
        if a>k-6:break
        if P[2*k-a] and P[2*k-a-6]:return True
    return False

def covered(margins):
    return max(*margins[1:4],min(margins[0],margins[4]))>0

def save(file,header,records):
    with (OUT/file).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(header);w.writerows(records)

def run_n(n,anchors):
    y=cutoff(n); T=2*n
    amounts=[]; records=[]; previous=set(); origins=set(); conditional=[]; eligibility=[]; sources=[]
    for j in range(5):
        S=T-18+6*j
        N=U=V=0; small=set(); big={}; eligible=set(); mids=set()
        for a in anchors:
            b=S-a
            if not rough(b,y) or not rough(b+12,y):continue
            eligible.add(b);N+=1
            l,r=factors[b],factors[b+12]
            assert max(len(l),len(r))<=1
            U+=bool(l);V+=bool(r)
            if l and r:
                if max(l[0],r[0])<=2*y:small.add(b)
                else:big[b]=(l[0],r[0])
            # Diagnostic: no residual hypothesis is assumed in the prime data.
            if P[b+6] and (j in (1,2,3) or (j==0 and P[a+12]) or (j==4 and a>=6 and P[a-6])):
                mids.add(b)
        direct=set(big) if j in SEEDS else set()
        step=direct | (previous & eligible)
        origins.update(direct)
        jump=origins & eligible
        assert direct<=step<=jump<=big.keys()
        eligibility.append(eligible);sources.append(direct)
        # Check independently from destination towards the allowed origins.
        for b in big:
            old=[i for i in SEEDS if i<=j and b in sources[i]]
            assert (b in jump)==bool(old)
            assert (b in step)==any(all(b in eligibility[k] for k in range(i,j+1)) for i in old)
        previous=step
        raw=N-U-V+len(small)
        m=[raw+len(x) for x in (set(),direct,step,jump,big)]
        assert m[-1]==sum(P[S-a] and P[S-a+12] for a in anchors if S-a>=2)
        conditional.append(N-U-V+len(small | jump | mids))
        amounts.append(m)
        records.append((S,raw,big,direct,step,jump,len(mids),len(mids & (small | big.keys()))))
    return list(zip(*amounts)),records,conditional

def band(lo,hi,variable=False):
    summary=[]; details=[]; controls=[]; counts=Counter(); linecounts=Counter()
    minimum=Counter(); routes=Counter(); conditional_counts=Counter()
    for n in range(lo,hi+1):
        assert all(any(center(k+i) for i in (-3,0,3)) for k in (n,n+3))
        if variable:
            sums=range(2*n-18,2*n+7,6)
            def eligible(a):return any(rough(s-a,17) and rough(s-a+12,17) for s in sums)
            anchors=list(islice((a for a in A if a<=2*n+4 and eligible(a)),isqrt(n)))
        else: anchors=A[:32]
        ms,lines,conditional=run_n(n,anchors)
        ok=[covered(m) for m in ms]
        cond=covered(conditional)
        conditional_counts['pass']+=cond
        conditional_counts['extra_after_jump']+=cond and not ok[3]
        conditional_counts['extra_with_actual_witness']+=cond and not ok[3] and ok[-1]
        conditional_counts['pass_without_catalogue_witness']+=cond and not ok[-1]
        assert not ok[3] or cond
        for method,positive,vals in zip(METHODS,ok,ms):
            counts[method]+=positive;linecounts[method]+=sum(x>0 for x in vals)
        if ok[-1] and not ok[0] and not variable:
            costs=[max(0,1-x) if e>0 else 999 for x,e in zip(ms[0],ms[-1])]
            c=min(costs[1:4]);e=costs[0]+costs[4]
            minimum[min(c,e)]+=1;routes['common' if c<e else 'outer' if e<c else 'tie']+=1
            controls.append((n,min(c,e),*map(int,ok),*[' '.join(map(str,row)) for row in ms]))
            for j,(s,raw,big,direct,step,jump,mid,both) in enumerate(lines):
                detail=' '.join(f'{s-b}:{b}:{r}:{q}' for b,(r,q) in sorted(big.items(),reverse=True))
                details.append((n,j,s,raw,costs[j] if costs[j]!=999 else '',detail,
                                ' '.join(str(s-b) for b in sorted(direct,reverse=True)),
                                ' '.join(str(s-b) for b in sorted(step,reverse=True)),
                                ' '.join(str(s-b) for b in sorted(jump,reverse=True)),mid,both))
    name='adaptive' if variable else 'fixed32'
    for method in METHODS:summary.append((lo,hi,name,method,counts[method],linecounts[method]))
    print(lo,hi,name,dict(counts),dict(linecounts),'minimum',dict(minimum),'paths',dict(routes),flush=True)
    keys=('pass','extra_after_jump','extra_with_actual_witness','pass_without_catalogue_witness')
    condrow=(lo,hi,name,*(conditional_counts[k] for k in keys))
    print('conditional only',condrow,flush=True)
    return summary,controls,details,[condrow]

if __name__=='__main__':
    result,controls,detail,conditional=band(25001,26000)
    assert len(controls)==48
    if result[2][4]>result[1][4] or result[3][4]>result[1][4]:
        res,cc,dd,cr=band(26001,27000)
        result+=res;controls+=cc;detail+=dd;conditional+=cr
        res,_,_,cr=band(26001,27000,True);result+=res;conditional+=cr
    res,_,_,cr=band(25001,26000,True);result+=res;conditional+=cr
    save('conditional.csv',['lo','hi','catalog','conditional_pass','extra_after_jump','extra_with_actual_witness','pass_without_catalogue_witness'],conditional)
    save('results.csv',['lo','hi','catalog','method','pairs_certified','individual_sums_positive'],result)
    save('controls.csv',['n','min_extra',*METHODS,*[m+'_five_margins' for m in METHODS]],controls)
    save('credits.csv',['n','j','S','short_margin','extra_needed_if_possible','all_large_a:b:r:s',
                        'direct_a','step_a','jump_a','prime_midpoint_candidates','actual_double_hits_among_midpoints'],detail)
