"""Replay R30's frozen seeds and jump rule. R31 changes only the two flanks."""
from collections import Counter, defaultdict
from itertools import islice
from math import isqrt
from pathlib import Path
import csv
import sys
OUT=Path(__file__).resolve().parent
sys.path.insert(0,str(OUT.parent/'round30'))
import transfer as t

# Extend only the in-memory sieve of the R30 implementation for the preregistered interval.
limit=56040
old=t.LIMIT
t.P.extend(bytes([1])*(limit-old))
t.factors.extend([] for _ in range(limit-old))
for p in range(2,isqrt(limit)+1):
    if t.P[p]:
        for x in range(max(p*p,((old+p)//p)*p),limit+1,p):
            t.P[x]=0;t.factors[x].append(p)
t.A=[a for a in range(2,limit-6) if t.P[a] and t.P[a+6]]

def save(name,header,rows):
    with (OUT/name).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(header);w.writerows(rows)

def endpoints(a,d):
    return bool(t.P[a+d] or (a>=d and t.P[a-d]))

SMALL_PRIMES=[r for r in range(2,isqrt(limit)+1) if t.P[r]]
INV30={r:pow(30,-1,r) for r in SMALL_PRIMES if r>5}

def direction_bound(S,y,rows):
    # Each bucket contains distinct prime-pair starts already passing the flank screens.
    groups=defaultdict(list)
    for a in rows:
        if t.rough(S-a+6,y):groups[a%30].append(a)
    lower=0
    for group in groups.values():
        lo=min(group);hi=max(group);loss=0
        for r in SMALL_PRIMES:
            if r<=y:continue
            stop=min(hi,S+6-r*r)
            if stop<lo:break
            start=lo+30*(((S+6-lo)*INV30[r])%r)
            if start<=stop:loss+=min(len(group),1+(stop-start)//(30*r))
        lower+=max(0,len(group)-loss)
    return lower

def audit():
    phases=defaultdict(Counter);bands=defaultdict(Counter);changes=[];examples=[];directional=[]
    for n in range(25001,28001):
        band=(n-1)//1000*1000+1
        assert all(any(t.center(k+i) for i in (-3,0,3)) for k in (n,n+3))
        T=2*n;y=t.cutoff(n);sums=range(T-18,T+7,6)
        adaptive=list(islice((a for a in t.A if a<=T+4 and
                         any(t.rough(s-a,17) and t.rough(s-a+12,17) for s in sums)),isqrt(n)))
        for label,A in [('fixed32',t.A[:32]),('adaptive',adaptive)]:
            stat=bands[band,label];ms,lines,cond=t.run_n(n,A)
            before=t.covered(ms[3]);v=list(ms[3]);flags=[];sets=[];gates=[];mids=[];bounds=[]
            for j in (1,3):
                S,_,big,_,_,jump,*_=lines[j]
                elig={a for a in A if t.rough(S-a,y) and t.rough(S-a+12,y)}
                hit={a for a in elig if not t.P[S-a] and not t.P[S-a+12]}
                known={a for a in hit if S-a not in big or S-a in jump}
                mid={a for a in elig if t.P[S-a+6]}
                gate=elig-known
                fresh=mid & gate; verified=fresh & hit
                g=ms[3][j];deficit=max(0,1-g)
                assert cond[j]==g+len(fresh)
                v[j]=g+len(verified)
                assert v[j]<=ms[-1][j]
                # Every apparent credit failing the double-composite check supplies a
                # concrete homogeneous gap-6 decomposition at its own target.
                for a in fresh-hit:
                    q=S-a+6;x=a+6 if j==1 else a
                    assert t.P[x] and t.P[q] and endpoints(x,6) and endpoints(q,6)
                    assert x+q==T+(0 if j==1 else 6)
                if S%5==1: assert verified<={5}
                counts=phases[band,label,n%5,j]
                counts.update(dict(lines=1,baseline_margin=g,deficit=deficit,midpoints=len(mid),
                   already=len(mid & known),new_candidates=len(fresh),confirmed=len(verified),
                   margin_after_verified=v[j],already_positive=int(g>0),
                   crossed_verified=int(g<=0<v[j]),crossed_conditional=int(g<=0<cond[j])))
                bound=direction_bound(S,y,gate)
                assert 0<=bound<=len(fresh)
                bounds.append(bound)
                counts.update(dict(directional_lower=bound,crossed_bound=int(g<=0<g+bound)))
                flags.append(cond[j]>0);sets.append(fresh);gates.append(gate);mids.append(mid)
                if (n,j) in ((25993,1),(26698,1),(26707,3)) and label=='fixed32':
                    for a in verified:
                        b=S-a;r=t.factors[b][0];s=t.factors[b+12][0]
                        w=next(p for p in A if t.P[S-p] and t.P[S-p+12])
                        examples.append((n,j,a,b,b+6,b+12,r,b//r,s,(b+12)//s,g,v[j],w,S-w))
            center=ms[-1][2]>0
            overlap=sets[0]&sets[1]
            assert not overlap or center
            for a in overlap:
                assert t.P[T-a-6] and t.P[T-a+6]
                if endpoints(a,12) or endpoints(a+6,12):
                    # Pure-endpoint restriction can fail in ordinary controls, yielding a homogeneous repair.
                    stat['overlaps_with_12_neighbor']+=1
            stat['overlap_rows']+=len(overlap)
            dl=max(0,1-ms[3][1]);dr=max(0,1-ms[3][3])
            # The central candidate list is intentionally restricted to R29's central rough pool.
            cpool=[a for a in A if t.rough(T-6-a,y) and t.rough(T+6-a,y)]
            central_ok=lambda a: t.P[T-a-6]+t.P[T-a+6]
            def surplus(part):
                return max(0,sum(central_ok(a) for a in part)-sum(a not in gates[0] or a not in gates[1] for a in part))
            flat=ref=0
            if not center:
                flat=surplus(cpool)
                group=defaultdict(list)
                for a in cpool:group[a%30].append(a)
                ref=sum(surplus(part) for part in group.values())
                assert flat<=ref<=len(sets[0])+len(sets[1])
                assert not (set(cpool)&gates[0]&gates[1]) and ref==0
            budget_applies=not center and dl>0 and dr>0
            if budget_applies:
                directional.append((n,label,dl,dr,*bounds,len(sets[0]),len(sets[1]),v[1]-ms[3][1],v[3]-ms[3][3]))
            flat_ok=budget_applies and flat>=dl+dr-1
            ref_ok=budget_applies and ref>=dl+dr-1
            assert not ref_ok or any(flags)
            after=t.covered(v); fork=after or all(flags)
            exact=t.covered(ms[-1])
            assert not after or exact
            # If neither flank has a mixed witness but both surpluses pass,
            # each has a spurious midpoint and the two corresponding homogeneous witnesses exist.
            if all(flags) and not exact:
                for j,fs in zip((1,3),sets):
                    assert any(t.P[sums[j]-a] or t.P[sums[j]-a+12] for a in fs)
            stat.update(dict(pairs=1,before=int(before),confirmed=int(after),fork=int(fork),
                  fork_beyond_catalogue_mixed=int(fork and not exact),exact=int(exact),
                  both_flanks_already=int(dl==dr==0),any_flank_already=int(min(dl,dr)==0),
                  first_flank_cross_verified=int(dl>0 and dr>0 and max(v[1],v[3])>0),
                  both_flanks_deficient_no_center=int(budget_applies),flat_pass=int(flat_ok),strat_pass=int(ref_ok),
                  directional_joint_pass=int(budget_applies and sum(bounds)>=dl+dr-1),
                  directional_one_flank=int(budget_applies and (bounds[0]>=dl or bounds[1]>=dr)),
                  directional_two_qualified=int(after or (ms[3][1]+bounds[0]>0 and ms[3][3]+bounds[1]>0)),
                  actual_one_flank=int(budget_applies and any(flags)),
                  bound_loss_only=int(budget_applies and any(flags) and bounds[0]<dl and bounds[1]<dr),
                  midpoint_count_insufficient=int(budget_applies and not any(flags)),
                  actual_midpoint_joint_pass=int(budget_applies and sum(map(len,sets))>=dl+dr-1),
                  conditional_any=int(any(flags)),new_qualified_vs_before=int(fork and not before)))
            if label=='fixed32' and not before:
                changes.append((n,n%5,ms[3][1],ms[3][3],v[1],v[3],cond[1],cond[3],
                                 int(after),int(fork),int(exact),flat,ref,max(0,dl+dr-1)))
    for k,s in bands.items():
        print(k,dict(s),flush=True)
    for name,groups,head in [('by_phase.csv',phases,['range_start','catalog','n_mod5','flank_j']),
                            ('results.csv',bands,['range_start','catalog'])]:
        keys=list(dict.fromkeys(k for s in groups.values() for k in s))
        save(name,head+keys,[(*k,*(s[x] for x in keys)) for k,s in sorted(groups.items())])
    save('controls.csv',['n','n_mod5','g_left','g_right','verified_left','verified_right','mid_left','mid_right','verified_pair','qualified_pair','exact_mixed','flat','stratified','joint_required'],changes)
    save('directional.csv',['n','catalog','deficit_lower','deficit_upper','bound_lower','bound_upper','available_lower','available_upper','verified_lower','verified_upper'],directional)
    save('examples.csv',['n','j','a','b','mid','b_plus_12','r','b_over_r','s','b_plus12_over_s','baseline','after','witness_left_base','witness_right_base'],examples)
if __name__=='__main__':audit()
