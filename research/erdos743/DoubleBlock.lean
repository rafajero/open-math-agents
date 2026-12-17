import Poles
import Mathlib.Combinatorics.Hall.Finite

/-!
Erdős 743 P11. Replacing one end of an incidence edge after redistributing leaves.
The geometric hypotheses giving the sets D, B and R are proved separately.
-/
namespace E743.MobileCut

def split {I : Type} (s : I → Bool) (D B : I → Prop) (r : I) : Prop :=
  ∃ d i, D d ∧ (B i ∨ i = r) ∧ s d ≠ s i

theorem change {I : Type} (s : I → Bool) (D B : I → Prop) (t r : I)
    (h : s r = s t) : split s D B r ↔ split s D B t := by
  constructor
  · rintro ⟨d,i,hd,hi,ne⟩
    rcases hi with hi | rfl
    · exact ⟨d,i,hd,Or.inl hi,ne⟩
    · exact ⟨d,t,hd,Or.inr rfl,by rw [← h]; exact ne⟩
  · rintro ⟨d,i,hd,hi,ne⟩
    rcases hi with hi | rfl
    · exact ⟨d,i,hd,Or.inl hi,ne⟩
    · exact ⟨d,r,hd,Or.inr rfl,by rw [h]; exact ne⟩

theorem obstruction {I : Type} (legal : (I → Bool) → Prop)
    (D B R : I → Prop) (t : I) :
    (¬ ∃ r s, R r ∧ legal s ∧ s r = s t ∧ split s D B r) ↔
    ∀ s, legal s → split s D B t → ∀ r, R r → s r ≠ s t := by
  constructor
  · intro h s hs hsep r hr he
    exact h ⟨r,s,hr,hs,he,(change s D B t r he).mpr hsep⟩
  · rintro h ⟨r,s,hr,hs,he,hsep⟩
    exact h s hs ((change s D B t r he).mp hsep) r hr he

theorem forced {I : Type} (legal : (I → Bool) → Prop)
    (D B R : I → Prop) (t : I)
    (block : ¬ ∃ r s, R r ∧ legal s ∧ s r = s t ∧ split s D B r)
    (s : I → Bool) (hs : legal s) (sep : split s D B t)
    (r q : I) (hr : R r) (hq : R q) : s r = s q := by
  have h := (obstruction legal D B R t).mp block s hs sep
  have two : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
  exact two _ _ _ (h r hr) (h q hq)

end E743.MobileCut

/-!
Erdős 743, P12. Global cut tests and the common Hall certificate.
Rafael Jerônimo de Lima e Silva (@rafajero), with Codex.
The geometric interpretation and the finite counterexample are separate.
-/
namespace E743.Intersection
open Finset E743.MobileCut
variable {I V J X : Type} [DecidableEq I] [DecidableEq V]
variable (L : I → Finset V)

def HallOK := ∀ s : Finset I, s.card ≤ (s.biUnion L).card
def Tight (s : Finset I) := (s.biUnion L).card = s.card
def MaxAvoid (w : I) (U : Finset I) :=
  w ∉ U ∧ Tight L U ∧ ∀ s, w ∉ s → Tight L s → s ⊆ U

theorem maxAvoidExists [Fintype I] (h : HallOK L) (w : I) :
    ∃! U, MaxAvoid L w U := by
  obtain ⟨U,hU,largest⟩ := E743.Cut.largest L (univ.erase w)
  have zero : E743.Cut.val L ∅ = 0 := by simp [E743.Cut.val]
  have lo := hU.2 ∅ (empty_subset _)
  have ok : MaxAvoid L w U := by
    refine ⟨fun hw => (mem_erase.mp (hU.1 hw)).1 rfl,?_,?_⟩
    · have le := h U
      unfold Tight
      rw [zero] at lo
      unfold E743.Cut.val at lo
      omega
    · intro s hs he
      apply largest
      refine ⟨fun i hi => mem_erase.mpr ⟨fun eq => hs (eq ▸ hi),mem_univ _⟩,?_⟩
      intro t _
      have ht := h t
      unfold Tight at he
      unfold E743.Cut.val
      omega
  exact ⟨U,ok,fun S hs => Subset.antisymm (ok.2.2 S hs.1 hs.2.1) (hs.2.2 U ok.1 ok.2.1)⟩

def force (w : I) (v : V) (j : I) := if j=w then ({v} : Finset V) else L j

theorem unchanged {s : Finset I} {w : I} (v : V) (h : w ∉ s) :
    s.biUnion (force L w v) = s.biUnion L := by
  ext x
  simp only [mem_biUnion]
  have e (j : I) (hj : j ∈ s) : force L w v j = L j :=
    if_neg (show j ≠ w from fun eq => h (eq ▸ hj))
  exact ⟨fun ⟨j,hj,hx⟩ => ⟨j,hj,by rw [e j hj] at hx; exact hx⟩,
    fun ⟨j,hj,hx⟩ => ⟨j,hj,by rw [e j hj]; exact hx⟩⟩

theorem withSlot {s : Finset I} {w : I} (v : V) (h : w ∉ s) :
    (insert w s).biUnion (force L w v) = insert v (s.biUnion L) := by
  rw [biUnion_insert,unchanged L v h]
  simp [force]

theorem forcedHall {w : I} {U : Finset I} (h : HallOK L)
    (mx : MaxAvoid L w U) (v : V) :
    HallOK (force L w v) ↔ v ∉ U.biUnion L := by
  constructor
  · intro ok bad
    have c := ok (insert w U)
    have hh := mx.2.1
    unfold Tight at hh
    rw [withSlot L v mx.1,insert_eq_of_mem bad,card_insert_of_notMem mx.1,hh] at c
    omega
  · intro hv s
    by_cases hw : w ∈ s
    · let t := s.erase w
      have nt : w ∉ t := notMem_erase _ _
      have eq : s = insert w t := (insert_erase hw).symm
      rw [eq,withSlot L v nt,card_insert_of_notMem nt]
      have ht := h t
      by_cases he : Tight L t
      · have nv : v ∉ t.biUnion L := by
          intro q
          obtain ⟨j,hj,hv'⟩ := mem_biUnion.mp q
          exact hv (mem_biUnion.mpr ⟨j,mx.2.2 t nt he hj,hv'⟩)
        rw [card_insert_of_notMem nv]
        omega
      · unfold Tight at he
        have := card_le_card (subset_insert v (t.biUnion L))
        omega
    · rw [unchanged L v hw]
      exact h s

def Usable (w : I) (v : V) :=
  ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ L i) ∧ f w = v

theorem usable_iff [Finite I] {w : I} {U : Finset I}
    (h : HallOK L) (mx : MaxAvoid L w U) (v : V) :
    Usable L w v ↔ v ∈ L w ∧ v ∉ U.biUnion L := by
  rw [← forcedHall L h mx,HallOK,Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨f,hf,mem,rfl⟩
    refine ⟨mem w,f,hf,fun i => ?_⟩
    by_cases a : i=w
    · simp [a,force]
    · simpa [force,a] using mem i
  · rintro ⟨hv,f,hf,mem⟩
    have eq : f w = v := by simpa [force] using mem w
    refine ⟨f,hf,fun i => ?_,eq⟩
    by_cases a : i=w
    · simpa [a,eq] using hv
    · simpa [force,a] using mem i

variable (legal : X → (J → Bool) → Prop) (D B : X → J → Prop) (t : X → J) (b : J)
def Active (x : X) := ∃ s, legal x s ∧ split s (D x) (B x) (t x)
def Kernel (r : J) := ∀ x, Active legal D B t x → ∀ s, legal x s → s r = s b
def Exit (R : J → Prop) := ∃ x r s, R r ∧ legal x s ∧ s r = s (t x) ∧ split s (D x) (B x) r

theorem intersection_iff
    (closed : ∀ x s u, legal x s → legal x u → legal x (fun j => xor (s j) (u j)))
    (old : ∀ x s, legal x s → split s (D x) (B x) (t x) → s b ≠ s (t x))
    (R : J → Prop) :
    ¬ Exit legal D B t R ↔ ∀ r, R r → Kernel legal D B t b r := by
  constructor
  · rintro block r hr x ⟨u,hu,hsep⟩ s hs
    have blk : ¬ ∃ r v, R r ∧ legal x v ∧ v r = v (t x) ∧ split v (D x) (B x) r :=
      fun h => block ⟨x,h⟩
    have eq : ∀ v, legal x v → split v (D x) (B x) (t x) → v r = v b := by
      intro v hv sep
      have two : ∀ a d c : Bool, a ≠ c → d ≠ c → a = d := by decide
      exact two _ _ _ ((obstruction _ _ _ _ _).mp blk v hv sep r hr) (old x v hv sep)
    by_cases sp : split s (D x) (B x) (t x)
    · exact eq s hs sp
    have e := eq u hu hsep
    obtain ⟨d,i,hd,hi,ne⟩ := hsep
    have si : s d = s i := by
      by_contra bad
      exact sp ⟨d,i,hd,hi,bad⟩
    have xorNe : ∀ a c k : Bool, a ≠ c → xor k a ≠ xor k c := by decide
    have xorInj : ∀ a c k : Bool, xor a k = xor c k → a = c := by decide
    have h := eq _ (closed x s u hs hu)
      ⟨d,i,hd,hi,by simp only [si]; exact xorNe _ _ _ ne⟩
    change xor (s r) (u r) = xor (s b) (u b) at h
    rw [e] at h
    exact xorInj _ _ _ h
  · rintro incl ⟨x,r,s,hr,hs,e,hsplit⟩
    have sp := (change s (D x) (B x) (t x) r e).mp hsplit
    exact old x s hs sp ((incl r hr x ⟨s,hs,sp⟩ s hs).symm.trans e)

theorem commonCertificate [Finite I] {w : I} {U : Finset I}
    (h : HallOK L) (mx : MaxAvoid L w U) (owner : V → J)
    (closed : ∀ x s u, legal x s → legal x u → legal x (fun j => xor (s j) (u j)))
    (old : ∀ x s, legal x s → split s (D x) (B x) (t x) → s b ≠ s (t x)) :
    ¬ Exit legal D B t (fun r => ∃ v, Usable L w v ∧ owner v = r) ↔
    ∀ v ∈ L w, ¬ Kernel legal D B t b (owner v) → v ∈ U.biUnion L := by
  rw [intersection_iff legal D B t b closed old]
  constructor
  · intro incl v hv bad
    by_contra nv
    exact bad (incl _ ⟨v,(usable_iff L h mx v).mpr ⟨hv,nv⟩,rfl⟩)
  · rintro allv _ ⟨v,use,rfl⟩
    obtain ⟨hv,nv⟩ := (usable_iff L h mx v).mp use
    by_contra bad
    exact nv (allv v hv bad)

variable (A : I → Finset I)

theorem tightClosed (idOk : ∀ i, i ∈ A i) (S : Finset I) :
    Tight A S ↔ S.biUnion A = S := by
  have le : S ⊆ S.biUnion A := fun i hi => mem_biUnion.mpr ⟨i,hi,idOk i⟩
  exact ⟨fun e => (eq_of_subset_of_card_le le (le_of_eq e)).symm,
    fun e => congrArg Finset.card e⟩

def Path (u w : I) := Relation.ReflTransGen (fun i j => j ∈ A i) u w

theorem reverseReach [Fintype I] (idOk : ∀ i, i ∈ A i) {w : I} {U : Finset I}
    (mx : MaxAvoid A w U) (u : I) : u ∈ U ↔ ¬ Path A u w := by
  classical
  have cl := (tightClosed A idOk U).mp mx.2.1
  constructor
  · intro hu walk
    apply mx.1
    clear mx
    unfold Path at walk
    induction walk with
    | refl => exact hu
    | tail h last ih =>
      exact cl ▸ (show _ ∈ U.biUnion A from mem_biUnion.mpr ⟨_,ih,last⟩)
  · intro no
    let S := univ.filter (fun v => ¬ Path A v w)
    have hS (v : I) : v ∈ S ↔ ¬ Path A v w := by simp [S]
    have nw : w ∉ S := fun e => (hS w).mp e Relation.ReflTransGen.refl
    have eq : S.biUnion A = S := by
      ext v
      constructor
      · intro hv
        obtain ⟨i,hi,e⟩ := mem_biUnion.mp hv
        exact (hS v).mpr fun path => (hS i).mp hi (Relation.ReflTransGen.head e path)
      · exact fun hv => mem_biUnion.mpr ⟨v,hv,idOk v⟩
    exact mx.2.2 S nw ((tightClosed A idOk S).mpr eq) ((hS u).mpr no)

theorem arcCycle [Fintype I] (idOk : ∀ i, i ∈ A i) (w v : I) :
    Usable A w v ↔ v ∈ A w ∧ Path A v w := by
  classical
  have hall : HallOK A :=
    fun S => card_le_card fun i hi => mem_biUnion.mpr ⟨i,hi,idOk i⟩
  obtain ⟨U,mx,_⟩ := maxAvoidExists A hall w
  rw [usable_iff A hall mx, (tightClosed A idOk U).mp mx.2.1, reverseReach A idOk mx,
    not_not]

/-- A fixed cut at the parent needs a whole assignment respecting the cut.
The right-hand side tests Hall separately on each side. -/
theorem colouredHall [Finite I] (want : I → Bool) (side : V → Bool) :
    (∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ L i ∧ side (f i) = want i) ↔
    ∀ c : Bool, ∀ S : Finset I, (∀ i ∈ S, want i = c) →
      S.card ≤ ((S.biUnion L).filter (fun v => side v = c)).card := by
  classical
  let P := fun i => (L i).filter (fun v => side v = want i)
  have eq : (∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ L i ∧ side (f i) = want i) ↔
      HallOK P := by
    rw [HallOK, Finset.all_card_le_biUnion_card_iff_existsInjective']
    simp [P]
  rw [eq]
  constructor
  · intro ok c S mono
    apply (ok S).trans
    apply card_le_card
    intro v hv
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hv
    obtain ⟨hv,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hv⟩,he.trans (mono i hi)⟩
  · intro ok S
    let part := fun c : Bool => S.filter fun i => want i = c
    let out := fun c : Bool => ((part c).biUnion L).filter (fun v => side v = c)
    have bound (c) : (part c).card ≤ (out c).card :=
      ok c _ fun _ h => (mem_filter.mp h).2
    have dj : Disjoint (out false) (out true) := by
      apply disjoint_left.mpr
      intro v h k
      exact Bool.false_ne_true ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
    have sub (c) : out c ⊆ S.biUnion P := by
      intro v h
      obtain ⟨e,q⟩ := mem_filter.mp h
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp e
      obtain ⟨hs,w⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨i,hs,mem_filter.mpr ⟨hv,q.trans w.symm⟩⟩
    have inc : S ⊆ part false ∪ part true := by
      intro i hi
      cases e : want i <;> simp [part,hi,e]
    exact (card_le_card inc).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (bound _) (bound _)).trans
        ((card_union_of_disjoint dj).symm.le.trans (card_le_card (union_subset (sub _) (sub _))))))

end E743.Intersection

/-!
Finite check (Python, not part of the formal theorems).

Take a marked prefix of the tree packing problem, with one unmarked gap
edge and a tree of each order 3..15, marks distinct. Row i comes from
deleting a tip and marking its neighbour. A mobile tip is unmarked in
its row. A donor at x is a row with a mobile tip at parent x, including
the gap. In the absence of direct unit and vacant-parent payments, try:

(1) On three sites p,w,z, permute independently in each row, transporting
marks, keeping the edge partition and distinct marks. For some donor d
at p and some non-gap row i with mobile tips w,z, require the images of
p in d and i to differ.

(2) Choose a mobile non-gap edge aw (parent a). Reassign all mobile
non-gap tips at a among those rows, preserving quotas, injectivity and
marks. Choose x distinct from a,w. Transpose x,w in a subset of rows,
preserving the partition and transported marks. Require different bits
on a donor at x and a non-gap row now having a mobile tip w before the
transposition.

Neither works in EXAMPLE. There are 90 eligible triples and 744 tests
of the second operation, totalling 15472 legal masks with repetitions.
All eight (a,w) having at least one active pivot have a fixed owner.
The example only refutes the disjunction on a given base. If x=a is
allowed and w is any mobile tip, exchange the tips 1,4 at 8 in rows 1,4,
then switch 8,3 in rows 1,7,8,10. The donor row 1 can pay by row 5.
The verifier uses actual edge and mark images. It normalizes row 0 by a
global permutation, and deduplicates identical images retaining the
queried site values. Each bit of a mask set indexes one subset of rows.
The statement after 'PYTHON BEGIN' can be extracted as plain Python.
-/
/-
PYTHON BEGIN
"""Erdos 743, P12. A finite obstruction to a specific local strategy.
Rafael Jeronimo de Lima e Silva (@rafajero), with Codex. Python 3.10+, no packages.
Run with assertions enabled. Each row consists of hexadecimal endpoint pairs.
Row 0 is the gap. Last word: marks of rows 1..13. No claim against tree packing.
"""
from itertools import combinations, permutations, product
from collections import Counter
from functools import reduce
from operator import or_
from math import prod
EXAMPLE = "0c 8a48 122a2d 9e252e1e 0389073818 4badcd0a3bbc 23295d1d266c5c 4e179dae7d136e69 de68060545ac4c8e3e 9a397a8b6d3458164657 277cbd3a4a362b1c9b0104 59795e3d4dab3c0e027b241b 1909475b370d8c1acebe6a5678 1514676b355a8d2c289c7e08490b 8257013ab6cde"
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
                        if x in (a,w) or not self.D[x]:continue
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

def check():
    assert __debug__
    X=Base(*read(EXAMPLE))
    assert not X.direct and all(o==[X.M[i]] for i,o in enumerate(X.orbits) if i)
    T=X.triples()
    counts=[sum(bool(q.get(k)) for _,_,q in T) for k in ['G2','pay','vac']]
    wins=[t for t,j,q in T if q.get('pay') or q.get('vac')]
    assert len(T)==455 and sum(bool(j) for t,j,q in T)==90 and counts==[0,23,35] and len(wins)==44
    C=X.cuts()
    checks=[r for l in C.values() for p,t in l for r in t]
    assert len(checks)==744 and not any(n for x,w,k,n in checks)
    assert [len(q) for q in C.values()]==[3,1,1,1,6,1,6]
    # The same family can be repaired. This time the pivot equals the parent.
    Y=X.swap(1,4,[1,4])
    assert not Y.direct and any(t==(3,4,8) and q.get("G2") for t,_,q in Y.triples(False))
    assert (57,1,3,1) in Y.swap(8,3,[1,7,8,10]).direct
    assert (68,7,1,3) in X.swap(1,4,[2,5,6,11]).direct
    print('G2, pay, vacancy:',counts,'G:',len(wins),'cut tests:',len(checks),'legal masks:',sum(k for x,w,k,n in checks))
    return T,C
if __name__=='__main__':check()
PYTHON END
-/
