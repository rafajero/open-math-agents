"""Adjacent-target audit. All catalogues share anchors across the five sums."""
import csv
from collections import Counter
from math import isqrt
from pathlib import Path

M = 50100
prime = bytearray([1]) * M
prime[:2] = bytes(2)
for p in range(2, isqrt(M)+1):
    if prime[p]:
        prime[p*p::p] = bytes((M-1-p*p)//p+1)
A = [a for a in range(2,M-24) if prime[a] and prime[a+6]]
B = [b for b in range(2,M-24) if prime[b] and prime[b+12]]

def pure(x, other):
    return not (x >= other and prime[x-other] or prime[x+other])

def bits(rows):
    return sum(1 << i for i in rows)

def sumset(left,right):
    rhs = bits(right)
    val = 0
    for a in left:
        val |= rhs << a
    return val

# Lines j=0,...,4 represent T-18+6j. Each mask enforces only the
# endpoint-purity conditions forced at T,T+6 by the indicated alignment.
LP = [[a for a in A if (j==4 or pure(a+6,12)) and (j==0 or pure(a,12))] for j in range(5)]
RP = [[b for b in B if (j>=3 or pure(b+12,6)) and (j<=1 or pure(b,6))] for j in range(5)]
full = sumset(A,B)
filtered = [sumset(LP[j],RP[j]) for j in range(5)]
clean = sumset(LP[2],RP[2])
all_sets = [set(B)]*5
right_sets = [set(r) for r in RP]
left_sets = [set(l) for l in LP]
rough = [x>=2 and all(x==p or x%p for p in (2,3,5,7,11,13,17)) for x in range(M)]
# Count each large prime divisor of each composite rough partner once.
factors = [[] for _ in range(M)]
for p in range(19,isqrt(M)+1):
    if prime[p]:
        for x in range(p*p,M,p):
            factors[x].append(p)

def classify(mask):
    if mask&14: return 'common'
    return {17:'extremes',1:'lower',16:'upper',0:'neither'}[mask]

def center6(k):
    return any(prime[2*k-p] and prime[2*k-p-6] for p in A if p<=k-6)

def audit():
    groups = {'r27_clean_misses':[n for n in range(301,24001) if not any((clean>>(2*n-off))&1 for off in (0,6,12,18))],
              'r27_last_1000':range(23001,24001),'fresh':range(24001,25001)}
    assert len(groups['r27_clean_misses']) == 423
    stats = []
    for band,ns in groups.items():
        counters = {}
        for n in ns:
            T=2*n
            assert all(any(center6(k+i) for i in (-3,0,3)) for k in (n,n+3))
            sums=[T-18+6*j for j in range(5)]
            catalog=[]
            for a in A:
                if a>sums[-1]-2: break
                if any(s-a>=2 and rough[s-a] and rough[s-a+12] for s in sums):
                    catalog.append(a)
                    if len(catalog)==isqrt(n): break
            for label,rows in [('first4',A[:4]),('first16',A[:16]),('first32',A[:32]),('adaptive',catalog),('all',None)]:
                for mode,right in [('ordinary',all_sets),('purity',right_sets)]:
                    cnt=counters.setdefault((label,mode),Counter())
                    if rows is None:
                        mask=sum((( (full if mode=='ordinary' else filtered[j])>>s)&1)<<j for j,s in enumerate(sums))
                    else:
                        mask=0
                        first=None
                        for rank,a in enumerate(rows,1):
                            hit=sum(1<<j for j,s in enumerate(sums) if s-a in right[j] and (mode=='ordinary' or a in left_sets[j]))
                            if first is None and hit&14:
                                first=rank
                                cnt['first_rank_sum']+=rank
                                # If several alignments first occur at the same rank, keep that tie.
                                for j in (1,2,3): cnt['first_j'+str(j)]+=bool(hit&(1<<j))
                                cnt['first_tie']+=(hit&14).bit_count()>1
                            mask |= hit
                            if mask==31: break
                        if mode=='ordinary' and not mask&14:
                            # Union bound on composite b or b+12 in the rough pool.
                            bounds=[]
                            corrected=[]
                            for s in (sums[0],sums[4]):
                                rough_b=[s-a for a in rows if s-a>=2 and rough[s-a] and rough[s-a+12]]
                                labels=[factors[b]+[-p for p in factors[b+12]] for b in rough_b]
                                total=sum(map(len,labels))
                                bounds.append(len(labels)-total)
                                rebates=Counter()
                                for row in labels:
                                    for root in row: rebates[root]+=len(row)-1
                                corrected.append(len(labels)-total+max(rebates.values(),default=0))
                            ok=min(bounds)>0
                            assert not ok or mask==17
                            cnt['certified_extremes']+=ok
                            assert min(corrected)<=0 or mask==17
                            cnt['star_extremes']+=min(corrected)>0
                    cnt[classify(mask)]+=1
                    if classify(mask)=='extremes' and not cnt['first_extreme_n']: cnt['first_extreme_n']=n
        for (label,mode),cnt in counters.items():
            assert sum(cnt[k] for k in ('common','extremes','lower','upper','neither'))==len(ns)
            stats.append((band,label,mode,cnt))
    keys=('common','extremes','lower','upper','neither','first_extreme_n','first_j1','first_j2','first_j3','first_tie','first_rank_sum','certified_extremes','star_extremes')
    with Path(__file__).with_name('results.csv').open('w') as f:
        w=csv.writer(f);w.writerow(('domain','catalog','mode',*keys))
        for band,label,mode,cnt in stats:
            w.writerow((band,label,mode,*(('' if (label=='all' and k.startswith('first_') and k!='first_extreme_n') or (k in ('certified_extremes','star_extremes') and (label=='all' or mode!='ordinary')) else cnt[k]) for k in keys)))

def models():
    # P is only the listed genuine primes. Recompute every endpoint,
    # homogeneous sum and cross-base sum inside this finite predicate.
    def endpoints(P,g):
        return {p for p in P if p-g in P or p+g in P}
    for offset,extra in ((0,18),(12,-6)):
        for b in B:
            if b+extra<2 or not prime[b+extra]: continue
            for a in A:
                n=(a+b+offset)//2
                if n<=300: continue
                P={a,a+6,b,b+12,b+extra}
                if any(x+y in (2*n,2*n+6) for g in (6,12) for x in endpoints(P,g) for y in endpoints(P,g)): continue
                assert (b+12 if offset==0 else b) in endpoints(P,6)
                print('lateral purity sharp',offset,'n,a,b',n,a,b)
                break
            else: continue
            break
        else: raise AssertionError(offset)
    for delta in (-18,24,36):
        for a in A:
            c=a+delta
            if c not in setA: continue
            for b in B:
                d=b+24-delta
                if d not in setB: continue
                L=a+b; n=(L+18)//2
                if n<=300 or n%3==0: continue
                P={a,a+6,b,b+12,c,c+6,d,d+12}
                l={p for p in P if p+6 in P};r={p for p in P if p+12 in P}
                if any(x+y in (L+6,L+12,L+18) for x in l for y in r): continue
                if any(x+y in (2*n,2*n+6) for g in (6,12) for x in endpoints(P,g) for y in endpoints(P,g)): continue
                print('finite support model',delta,'n,a,b,c,d',n,a,b,c,d)
                break
            else: continue
            break
        else: raise AssertionError(delta)

if __name__=='__main__':
    setA,setB=set(A),set(B)
    models()
    audit()
