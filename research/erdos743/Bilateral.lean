import DoubleBlock

/-!
Erdős 743 P13. A binary cut with a free diagonal and mobile slots.
Rafael Jerônimo de Lima e Silva (@rafajero), with Codex.
The rows, slots and old-cut obstruction are abstract parameters.
-/
namespace E743.Bilateral
open Finset E743.Intersection E743.MobileCut
variable {I J V : Type}

def Mixed (D : J → Prop) (s : J → Bool) :=
  ∃ d e, D d ∧ D e ∧ s d ≠ s e

theorem roles (s : J → Bool) (D B : J → Prop) (b : I → J) (w : I)
    (hb : ∀ v, D (b v)) (f : I → I) (t : I → J)
    (agree : ∀ v, v ≠ w → s (b (f v)) = s (t v))
    (old : (∀ v, v ≠ w → s (b v) = s (t v)) → ¬ split s D B (b w)) :
    split s D B (b (f w)) ↔ Mixed D s := by
  constructor
  · intro win
    by_contra no
    have mono (u v : I) : s (b u) = s (b v) := by
      by_contra ne
      exact no ⟨_,_,hb u,hb v,ne⟩
    exact old (fun v hv => (mono v (f v)).trans (agree v hv))
      ((change s D B (b w) (b (f w)) (mono _ _)).mp win)
  · rintro ⟨d,e,hd,he,ne⟩
    by_cases h : s d = s (b (f w))
    · exact ⟨e,_,he,Or.inr rfl,fun eq => ne (h.trans eq.symm)⟩
    · exact ⟨d,_,hd,Or.inr rfl,h⟩

theorem normalize (D : J → Prop) (ok : (J → Bool) → Prop)
    (flip : ∀ s, ok s → ok (fun i => !(s i))) (p : J) :
    (∃ s, ok s ∧ Mixed D s) ↔ ∃ s, ok s ∧ Mixed D s ∧ s p = false := by
  constructor
  · rintro ⟨s,hs,d,e,hd,he,h⟩
    cases hp : s p with
    | false => exact ⟨s,hs,⟨d,e,hd,he,h⟩,hp⟩
    | true =>
      refine ⟨_,flip s hs,⟨d,e,hd,he,?_⟩,by simp [hp]⟩
      simpa using h
  · rintro ⟨s,hs,h,_⟩
    exact ⟨s,hs,h⟩

def ones (q : I → Bool) (S : Finset I) := (S.filter fun i => q i = true).card

theorem countBoth (q : I → Bool) (S : Finset I) :
    ones q S + (S.filter fun i => q i = false).card = S.card := by
  simpa [ones] using card_filter_add_card_filter_not (s := S) (fun i => q i = true)

variable [DecidableEq V]
def Band (L : I → Finset V) (q : I → Bool) (r : V → Bool) (S : Finset I) :=
  ones q S ≤ ones r (S.biUnion L) ∧
    ones r (S.biUnion L) + S.card ≤ ones q S + (S.biUnion L).card

theorem band_iff [Finite I] (L : I → Finset V) (q : I → Bool) (r : V → Bool) :
    (∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ L i ∧ r (f i) = q i) ↔
    ∀ S, Band L q r S := by
  classical
  rw [colouredHall]
  constructor
  · intro h S
    have b (c : Bool) : (S.filter fun i => q i = c).card ≤
        ((S.biUnion L).filter fun v => r v = c).card := by
      apply (h c _ (fun _ h => (mem_filter.mp h).2)).trans
      apply card_le_card
      intro v hv
      obtain ⟨a,e⟩ := mem_filter.mp hv
      obtain ⟨i,hi,d⟩ := mem_biUnion.mp a
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_filter.mp hi).1,d⟩,e⟩
    refine ⟨b true,?_⟩
    have := b false
    have hq := countBoth q S
    have hr := countBoth r (S.biUnion L)
    omega
  · intro h c S mono
    have eq : S.filter (fun i => q i = c) = S := filter_true_of_mem mono
    obtain ⟨lo,hi⟩ := h S
    cases c with
    | true => unfold ones at lo; rwa [eq] at lo
    | false =>
      have hq := countBoth q S
      have hr := countBoth r (S.biUnion L)
      rw [eq] at hq
      omega

variable [DecidableEq I] [Fintype I]
omit [Fintype I] in
theorem mass (C : Finset I) (f : I → I) (inj : Function.Injective f)
    (stay : ∀ i ∈ C, f i ∈ C) (r q : I → Bool) (eq : ∀ i ∈ C, r (f i) = q i) :
    ones r C = ones q C := by
  have onto : C.image f = C := eq_of_subset_of_card_le
    (image_subset_iff.mpr stay) (card_image_of_injective C inj).symm.le
  have he : (C.filter (fun i => q i = true)).image f = C.filter (fun i => r i = true) := by
    ext i
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨stay v a,(eq v a).trans b⟩
    · intro h
      obtain ⟨hi,hr⟩ := mem_filter.mp h
      rw [← onto] at hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,(eq v hv).symm.trans hr⟩,rfl⟩
  unfold ones
  rw [← he,card_image_of_injective _ inj]

theorem component (L : I → Finset I) (idOk : ∀ i, i ∈ L i)
    (f : I → I) (inj : Function.Injective f) (adm : ∀ i, f i ∈ L i)
    (C : Finset I) (closed : ∀ i ∈ C, ∀ j ∈ L i, Path L j i → j ∈ C)
    (r q : I → Bool) (eq : ∀ i, r (f i) = q i) :
    ones r C = ones q C := by
  apply mass C f inj _ r q (fun i _ => eq i)
  intro i hi
  exact closed i hi _ (adm i) (((arcCycle L idOk i (f i)).mp ⟨f,inj,adm,rfl⟩).2)

theorem freeBit (w : I) (f : I → I) (inj : Function.Injective f)
    (r t : I → Bool) (eq : ∀ i, i ≠ w → r (f i) = t i) :
    ones r univ = ones t (univ.erase w) + if r (f w) then 1 else 0 := by
  rw [mass univ f inj (fun _ _ => mem_univ _) r (r ∘ f) (fun _ _ => rfl)]
  have he : (univ.erase w).filter (fun i => (r ∘ f) i = true) =
      (univ.erase w).filter (fun i => t i = true) :=
    filter_congr fun i hi => by simp [eq i (mem_erase.mp hi).1]
  unfold ones
  conv => lhs; rw [← insert_erase (mem_univ w),filter_insert,he]
  cases h : r (f w) <;> simp [h]

/-- All legal fixed links, including the holder constraint, are in H.
The old obstruction is needed only for cuts that respect the original owners. -/
theorem pivot_iff (L : I → Finset I) (w : I) (b t : I → J)
    (D B : J → Prop) (hb : ∀ i, D (b i))
    (H : (J → Bool) → Prop) (flip : ∀ s, H s → H (fun j => !(s j)))
    (old : ∀ s, H s → (∀ i, i ≠ w → s (b i) = s (t i)) → ¬ split s D B (b w)) :
    (∃ (s : J → Bool) (f : I → I), H s ∧ Function.Injective f ∧
      (∀ i, f i ∈ L i) ∧ (∀ i, i ≠ w → s (b (f i)) = s (t i)) ∧
      split s D B (b (f w))) ↔
    ∃ s, H s ∧ Mixed D s ∧
      ∀ S, Band L (fun i => if i = w then false else s (t i)) (s ∘ b) S := by
  constructor
  · rintro ⟨s,f,hs,hf,ha,e,h⟩
    let ok := fun u : J → Bool => H u ∧ ∀ i, i ≠ w → u (b (f i)) = u (t i)
    have comp : ∀ u, ok u → ok (fun j => !(u j)) :=
      fun u hu => ⟨flip u hu.1,fun i hi => congrArg Bool.not (hu.2 i hi)⟩
    obtain ⟨u,hu,hm,h0⟩ := (normalize D ok comp (b (f w))).mp
      ⟨s,⟨hs,e⟩,(roles s D B b w hb f t e (old s hs)).mp h⟩
    refine ⟨u,hu.1,hm,(band_iff L _ _).mp ⟨f,hf,fun i => ⟨ha i,?_⟩⟩⟩
    by_cases he : i = w
    · simpa [he] using h0
    · simpa [he] using hu.2 i he
  · rintro ⟨s,hs,hm,h⟩
    obtain ⟨f,hf,e⟩ := (band_iff L _ _).mpr h
    have eq (i : I) (hi : i ≠ w) : s (b (f i)) = s (t i) := by
      simpa [hi] using (e i).2
    exact ⟨s,f,hs,hf,fun i => (e i).1,eq,(roles s D B b w hb f t eq (old s hs)).mpr hm⟩

/-- Restrict to a single strongly connected class via a reachability test. -/
theorem prune_iff (L : I → Finset I) (idOk : ∀ i, i ∈ L i)
    (q r : I → Bool) [DecidableRel (fun i j => Path L i j)] :
    (∀ S, Band L q r S) ↔
    ∀ S, Band (fun i => (L i).filter (fun j => Path L j i)) q r S := by
  rw [← band_iff,← band_iff]
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨f,hf,fun i => ⟨mem_filter.mpr ((arcCycle L idOk i (f i)).mp
      ⟨f,hf,fun j => (he j).1,rfl⟩),(he i).2⟩⟩
  · rintro ⟨f,hf,he⟩
    exact ⟨f,hf,fun i => ⟨(mem_filter.mp (he i).1).1,(he i).2⟩⟩

/-- In a complete class the total balance already suffices. -/
theorem complete_iff (q r : I → Bool) :
    (∀ S, Band (fun _ : I => (univ : Finset I)) q r S) ↔ ones q univ = ones r univ := by
  rw [← band_iff]
  constructor
  · rintro ⟨f,hi,h⟩
    exact (mass univ f hi (fun _ _ => mem_univ _) r q (fun i _ => (h i).2)).symm
  · intro eq
    rw [colouredHall]
    intro c S mono
    rcases S.eq_empty_or_nonempty with e | ⟨i,hi⟩
    · simp [e]
    have allU : (S.biUnion fun _ => (univ : Finset I)) = univ :=
      eq_univ_of_forall (fun j => mem_biUnion.mpr ⟨i,hi,mem_univ j⟩)
    rw [allU]
    have le : S.card ≤ (univ.filter fun i => q i = c).card :=
      card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,mono j hj⟩
    cases c with
    | true => exact le.trans eq.le
    | false =>
      have hq := countBoth q univ
      have hr := countBoth r univ
      omega

/-- At an external parent two edges to the three sites now have the
same owner. The remaining constraint is exactly one equality. -/
theorem sibling (p w z t : Fin 3) (hp : p ≠ w) (hz : p ≠ z) (hw : w ≠ z) :
    (t ≠ w ∧ t ≠ z) ↔ t = p := by
  omega

theorem siblingPay (p w z t d : Fin 3) (hp : p ≠ w) (hz : p ≠ z) (hw : w ≠ z) :
    ((t ≠ w ∧ t ≠ z) ∧ d ≠ p) ↔ t = p ∧ (d = w ∨ d = z) := by
  rw [sibling p w z t hp hz hw]
  have h := sibling p w z d hp hz hw
  simp only [Ne, ← h, not_and_or, not_not]
end E743.Bilateral

/-!
Finite obstructions O44 and O45 for the marked tree packing strategy.

Use the conventions of DoubleBlock.lean. In addition to the distinct
pivot move in that file, now allow x = a, even with w outside W_a,
provided w has a mobile non-gap payer. Each base below blocks the
two-tip triple and both kinds of binary move simultaneously. In O45
even simultaneous reassignment at all parents with the same quotas
fails to enable a donor versus mobile non-gap payer cut.

This is a counterexample to an auxiliary disjunction on a fixed base.
Both examples admit a two-tip triple AFTER exchanging two mobile tips.
The finite check below enumerates the actual binary choices.

For a coincident pivot a and w in W_a, label slots by their original
tips, with owner b(v). Link the owners of av and wv for each site v
outside W_a and the pivot pair. Link both mark holders when present.
Take a union of components. Its membership bit on b(v) is the slot
bit. For v different from w request the bit of the owner of wv.
By complementation request zero at w. Under the old obstruction the
donor bits must be mixed. The exact remaining test is pivot_iff.
The band is Hall on each colour. In O44, for a=1 and w=8, putting
half weight on the component {7,9}, unit weight on {1,3,6,8,12,13}
and zero elsewhere passes all the relaxed bands, with donors 1,11
opposite. Component balances force all donors to zero for binary bits.

The Python block is an independent finite check and is not part of
the Lean proof. Extract the lines between the markers and run with
Python 3.10 or later, assertions enabled. The two records give the
edge lists in hexadecimal, one word per row, followed by the marks.
-/
/-
PYTHON BEGIN
from itertools import combinations, permutations, product
from collections import Counter
from functools import reduce
from operator import or_
from math import prod
def read(s):
    *rows, marks = s.split()
    assert all(len(row)%2==0 for row in rows)
    return [[tuple(int(v,16) for v in e) for e in zip(row[::2],row[1::2])] for row in rows], [None]+[int(v,16) for v in marks]

def edge(u,v):
    return (u,v) if u<v else (v,u)

class Base:
    def __init__(self,E,M):
        self.E,self.M=E,M
        self.I=I=range(len(E))
        self.V=V=range(len(E)+1)
        assert Counter(edge(*e) for row in E for e in row)==Counter(combinations(V,2))
        assert len(set(M))==len(M)==len(E) and M[0] is None
        self.D,self.B,self.W=({u:[] for u in V} for _ in range(3))
        self.tips,self.direct,self.orbits,self.adj=[],[],[],[]
        for i,row in enumerate(E):
            H={u:[] for u in V}
            for u,v in row:
                H[u].append(v)
                H[v].append(u)
            def form(u,p=None):
                return tuple(sorted(form(v,u) for v in H[u] if v!=p))
            seen={row[0][0]}
            for _ in V:
                seen|={v for u in seen for v in H[u]}
            assert len(row)==i+1 and len(seen)==i+2 and seen=={u for u in V if H[u]}
            assert not i or M[i] in seen
            self.adj.append(H)
            self.orbits.append(sorted(u for u in seen if form(u)==form(M[i])) if i else [])
            for w in V:
                if len(H[w])==1:
                    a=H[w][0]
                    self.tips.append((i,a,w))
                    if w!=M[i]:
                        if i not in self.D[a]: self.D[a].append(i)
                        if i:
                            self.B[w].append(i)
                            self.W[a].append((w,i))
        for i,a,w in self.tips:
            if a not in M: self.direct.append((68,i,a,w))
            if w==M[i]: continue
            sums={0}
            for j in I:
                if M[j]!=a:
                    sums|={k+len(self.adj[j][a])-(i==j) for k in sums}
            if {1,len(V)-2}&sums: self.direct.append((57,i,a,w))

    def triples(self,full=True):
        # Actual edge and mark images, by row. Global renaming fixes row 0.
        I,V,M=self.I,self.V,self.M
        result=[]
        for X in combinations(V,3):
            J=[(p,d,i) for p in X for d in self.D[p] for i in I[1:]
               if all(i in self.B[v] for v in X if v!=p)]
            if not full and not J: continue
            options=[]
            for i in I:
                seen=set()
                row=[]
                for perm in permutations(X):
                    f=list(V)
                    for p,t in zip(X,perm): f[p]=t
                    mask=0
                    for u,v in self.E[i]:
                        a,b=edge(f[u],f[v])
                        mask|=1<<(a*len(V)+b)
                    if i: mask|=1<<(len(V)**2+f[M[i]])
                    # Preserve the exact queried images even on absent vertices.
                    sig=mask,tuple(f[p] for p,d,k in J if i in (d,k))
                    if sig not in seen:
                        row.append((mask,f))
                        seen.add(sig)
                    if not i: break
                options.append(row)
            F=[None]*len(I)
            cnt=Counter()
            def go(left,used):
                if not left:
                    cnt['checked']+=1
                    if any(F[d][p]!=F[i][p] for p,d,i in J):cnt['G2']+=1
                    if not full:return
                    taken={F[i][M[i]] for i in I[1:]}
                    if any(F[i][a] not in taken for i,a,w in self.tips):cnt['vac']+=1
                    if any(F[i][a]==F[j][u] for i,a,w in self.tips if M[i]!=w
                           for j,b,u in self.tips if j!=i and M[j]!=u):cnt['pay']+=1
                    return
                best=7
                for i in left:
                    q=[t for t in options[i] if not t[0]&used]
                    if not q:return
                    if len(q)<=best: best,h,opts=len(q),i,q
                for bits,f in opts:
                    F[h]=f
                    go([i for i in left if i!=h],used|bits)
            go(I,0)
            assert cnt['checked']>0
            result.append((X,len(J),dict(cnt)))
        return result

    def at(self,a):
        W=self.W[a]
        T=[w for w,i in W]
        O=[i for w,i in W]
        # Actual owner vectors, deduplicating permutations of repeated slots.
        for P in sorted(set(permutations(O))):
            if any(b!=r and self.adj[r][w] for w,b,r in zip(T,O,P)):continue
            E=[[e for e in row if not(a in e and any(w in e for w in T))] for row in self.E]
            for w,r in zip(T,P): E[r].append(edge(a,w))
            Y=Base(E,self.M)
            assert Y.D==self.D and Y.orbits==self.orbits
            yield P,Y

    def cuts(self):
        # Bit k of a set of masks represents the k-th subset of rows.
        N=1<<len(self.I)
        allbits=(1<<N)-1
        col=[allbits//((1<<(1<<i))+1) for i in self.I]
        stats={}
        for a,W in self.W.items():
            if not W:continue
            tab=[]
            for P,Y in self.at(a):
                tests=[]
                for w,b in W:
                    for x in self.V:
                        if x==w or not self.D[x]:continue
                        # For each row flip x,w independently. Eliminate masks
                        # with any repeated edge or repeated transported mark.
                        legal=allbits
                        seen={}
                        for i,row in enumerate(Y.E):
                            for flip,bit in [(False,col[i]),(True,allbits^col[i])]:
                                def f(v): return w if flip and v==x else x if flip and v==w else v
                                keys=[edge(f(u),f(v)) for u,v in row if x in (u,v) or w in (u,v)]
                                if Y.M[i] in (x,w):keys.append(f(Y.M[i]))
                                for key in keys:
                                    legal &= ~(bit & seen.get(key,0))
                                    seen[key]=bit|seen.get(key,0)
                        assert legal&1
                        win=reduce(or_,(col[d]^col[i] for d in Y.D[x] for i in Y.B[w]),0)
                        tests.append((x,w,legal.bit_count(),(legal&win).bit_count()))
                tab.append((P,tests))
            stats[a]=tab
        return stats

    def swap(self,x,w,S):
        def f(i,v):return w if i in S and v==x else x if i in S and v==w else v
        return Base([[(f(i,u),f(i,v)) for u,v in row] for i,row in enumerate(self.E)],
                    [f(i,v) for i,v in enumerate(self.M)])

def coupled(X):
    P=[a for a in X.V if X.W[a]]
    H=[{edge(*e)for e in row}for row in X.E]
    for a in P:
        for v,i in X.W[a]:H[i].remove(edge(a,v))
    opts={}
    for a in P:
        W=X.W[a]
        T,O=zip(*W)
        opts[a]=[tuple(zip(T,R))for R in sorted(set(permutations(O)))if all(all(v not in e for e in H[r])for v,r in zip(T,R))]
    print('independent after deletion',[(k,len(v))for k,v in opts.items()],flush=True)
    P.sort(key=lambda a:len(opts[a]))
    def walk(j,seen,path):
        if j==len(P):yield path;return
        a=P[j]
        for T in opts[a]:
            if not seen.isdisjoint(T):continue
            yield from walk(j+1,seen.union(T),path+[(a,T)])
    stats=Counter();best=None
    for moves in walk(0,set(),[]):
        y=[t.copy() for t in H];diff=[]
        for a,T in moves:
            for v,i in T:
                y[i].add(edge(a,v))
                if (v,i) not in X.W[a]:diff.append([a,v,i])
        Y=Base([sorted(t)for t in y],X.M)
        assert Y.D==X.D and Y.orbits==X.orbits and not Y.direct
        stats['bases']+=1
        def win():
            c={e:i for i,row in enumerate(y)for e in row}
            for x in X.V:
                if not Y.D[x]:continue
                for w in X.V:
                    if not Y.B[w]:continue
                    C={Y.D[x][0]}
                    E=[(c[edge(x,v)],c[edge(w,v)])for v in X.V if v not in (x,w)]
                    if w in X.M:E.append((X.M.index(x),X.M.index(w)))
                    last=0
                    while last!=len(C):
                        last=len(C)
                        for i,j in E:
                            if i in C or j in C:C.update([i,j])
                    if not C.issuperset(Y.D[x]+Y.B[w]):return x,w
        q=win()
        if q:
            stats['paid']+=1
            if best==None or len(diff)<best[0]:
                best=(len(diff),diff,q);print('best',best,flush=True)
        if stats['bases']%5000==0:print(stats,flush=True)
    return stats['bases'],stats['paid']

def run(record, eligible, G, separate, same, joint, move):
    assert __debug__
    X=Base(*read(record))
    assert not X.direct and all(X.orbits[i]==[X.M[i]] for i in X.I[1:])
    T=X.triples()
    assert len(T)==455 and sum(bool(j) for t,j,h in T)==eligible
    assert all(not h.get('G2') for t,j,h in T)
    assert sum(bool(h.get('pay') or h.get('vac')) for t,j,h in T)==G
    tests=[(a==x,k,n) for a,g in X.cuts().items() for P,A in g for x,w,k,n in A]
    assert not any(n for bit,k,n in tests)
    for target,ref in [(False,separate),(True,same)]:
        nums=[k for bit,k,n in tests if bit==target]
        assert (len(nums),sum(nums))==ref
    # Check the enlarged pivot domain, including w outside W_a.
    pairs=0
    for a in X.V:
        if not X.W[a]:continue
        for w in X.V:
            if not X.B[w]:continue
            pairs+=1
            for _,Y in X.at(a):
                c={edge(*e):i for i,row in enumerate(Y.E) for e in row}
                links=[(c[edge(a,v)],c[edge(w,v)]) for v in X.V if v not in (a,w)]
                if w in Y.M:links.append((Y.M.index(a),Y.M.index(w)))
                comp={Y.D[a][0]}
                for _ in Y.I:
                    for i,j in links:
                        if i in comp or j in comp:comp.update((i,j))
                assert comp.issuperset(Y.D[a]+Y.B[w])
    assert pairs==42 and coupled(X)==joint
    a,w,v,p,z,b,r=move
    assert dict(X.W[a])[w]==b and dict(X.W[a])[v]==r and dict(X.W[a])[z]==r
    Y=X.swap(w,v,[b,r])
    assert not Y.direct and dict(Y.W[a])[w]==r and dict(Y.W[a])[z]==r
    assert any(set(t)=={p,w,z} and h.get('G2') for t,j,h in Y.triples(False))
    print('verified',eligible,G,separate,same,joint,move)
run("7b 0116 24262c 23092989 487869799e 588cbc3d4dbd ab6c0d8dadbece 140a1a0c5c5d7d1e 34477a9a3b8b9dcdde 04063657593a8aac4e7e 021215284a6b5b3c4c3e6e 030525461737186a4b1c2eae 134556270868390b9b7c1d2d5e 3507673819492a5a1b2b9c6d0e8e 123456789abcd",80,21,(525,11940),(75,1808),(45,6),(13,4,0,10,8,5,6))
run("68 0113 022c2e 364b6b0b 347bab3cbc 56171a6c7c1e 45486a8a5dcdde 0578893a5a5c3e9e 3538799b4dadbd5e7e 46270858592a0c4c2d6d 0424261969ac1d3d7d0ece 230616374718099a2b9c4e8e 15250729494a7a1b3b8c0d8dbe 120314576728390a5b8b1c9d6eae 123456789abcd",96,11,(553,12828),(79,2280),(54,0),(1,10,3,6,0,5,1))
PYTHON END
-/
