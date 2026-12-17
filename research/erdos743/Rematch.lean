import Residual

/- Erdős 743, P7. Auxiliary criteria for an arbitrary finite family. -/
namespace E743.Rematch
open Finset
variable {I V : Type} [DecidableEq V]
open scoped Classical

def SDR (L : I → Finset V) := ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ L i

theorem twoSites [Finite I] (L K : I → Finset V) (A : Finset V) (small : A.card ≤ 2)
    (ok : SDR L) (sub : ∀ i, K i ⊆ L i) (loc : ∀ i, L i \ K i ⊆ A) :
    ¬ SDR K ↔ ∃ S : Finset I,
      ((S.biUnion L).card = S.card ∧ 1 ≤ (S.biUnion L \ S.biUnion K).card) ∨
      ((S.biUnion L).card = S.card + 1 ∧ (S.biUnion L \ S.biUnion K).card = 2) := by
  have good := (all_card_le_biUnion_card_iff_existsInjective' L).mpr ok
  unfold SDR
  rw [← all_card_le_biUnion_card_iff_existsInjective', not_forall]
  apply exists_congr
  intro S
  have hin : S.biUnion K ⊆ S.biUnion L := by
    intro x h
    obtain ⟨i,u,v⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,u,sub i v⟩
  have hout : S.biUnion L \ S.biUnion K ⊆ A := by
    intro x h
    obtain ⟨b,c⟩ := mem_sdiff.mp h
    obtain ⟨i,u,v⟩ := mem_biUnion.mp b
    exact loc i (mem_sdiff.mpr ⟨v,fun t => c (mem_biUnion.mpr ⟨i,u,t⟩)⟩)
  have := card_le_card hout
  have h := card_sdiff_add_card_eq_card hin
  specialize good S
  omega

/-- I indexes only marked colours. D is empty for the auxiliary donor. -/
noncomputable def trim (L : I → Finset V) (D B : Finset I) (z p : V) (i : I) :=
  (L i).filter fun v => (i ∈ D → v ≠ z) ∧ (i ∈ B → v ≠ p)

theorem compat (L : I → Finset V) (D B : Finset I) (z p : V) :
    SDR (trim L D B z p) ↔ ∃ f : I → V, Function.Injective f ∧
      (∀ i, f i ∈ L i) ∧ (∀ i ∈ D, f i ≠ z) ∧ (∀ i ∈ B, f i ≠ p) := by
  simp only [SDR, trim, mem_filter, forall_and]

theorem localize (L : I → Finset V) (D B : Finset I) (z p : V) (i : I) :
    L i \ trim L D B z p i ⊆ ({z,p} : Finset V) := by
  intro x h
  simp only [trim,mem_sdiff,mem_filter,mem_insert,mem_singleton] at *
  by_contra! e
  exact h.2 ⟨h.1,fun _ => e.1,fun _ => e.2⟩

end E743.Rematch

namespace E743.Slide
open Finset
variable {I V : Type} [DecidableEq I] {N : I → V → Finset V} {P : I → V → Prop}
  {v : V} {d : I}

theorem payOne (hd : 0 < (N d v).card) :
    Pay N P v d 1 ↔
    ((N d v).card = 2 ∧ ¬ P d v) ∨
    ∃ j, j ≠ d ∧ (N j v).card = 1 ∧ ¬ P j v := by
  constructor
  · rintro ⟨B,f,h⟩
    have step : ∀ A : Finset I, A ⊆ B → d ∉ A → (∑ i ∈ A, (N i v).card) = 1 →
        ∃ j, j ≠ d ∧ (N j v).card = 1 ∧ ¬ P j v := by
      intro A sub miss one
      obtain ⟨j,hj,pos⟩ : ∃ j ∈ A, (N j v).card ≠ 0 := by
        by_contra! e
        have := sum_eq_zero e
        omega
      have b := single_le_sum (f := fun i => (N i v).card) (fun _ _ => Nat.zero_le _) hj
      exact ⟨j,fun eq => miss (eq ▸ hj),by omega,f j (sub hj)⟩
    split at h
    next hit =>
      have a := sum_erase_add (s := B) (fun i => (N i v).card) hit
      by_cases two : (N d v).card = 2
      · exact Or.inl ⟨two,f d hit⟩
      exact Or.inr (step _ (erase_subset d B) (notMem_erase d B) (by omega))
    next miss => exact Or.inr (step B (Subset.rfl) miss h)
  · rintro (⟨h,l⟩|⟨j,e,h,l⟩)
    · exact ⟨{d},by simpa using l,by simp [h]⟩
    exact ⟨{j},by simpa using l,by simp [h,Ne.symm e]⟩

theorem payFull [Fintype I] {q : ℕ} (tot : ∑ i, (N i v).card = q+1)
    (inc : ∀ i, P i v → 0 < (N i v).card)
    (don : 0 < (N d v).card) (protect : P d v → 1 < (N d v).card) :
    Pay N P v d q ↔ ∀ i, ¬ P i v := by
  constructor
  · rintro ⟨B,f,h⟩ i pi
    have miss : i ∉ B := fun l => f i l pi
    have eq := sum_add_sum_compl B (fun j => (N j v).card)
    rw [tot,h] at eq
    have lb : ∀ j ∉ B, (N j v).card ≤ ∑ k ∈ Bᶜ, (N k v).card :=
      fun j l => single_le_sum (f := fun k => (N k v).card) (fun _ _ => Nat.zero_le _) (mem_compl.mpr l)
    have a := lb i miss
    have pos := inc i pi
    split at eq
    · omega
    next m =>
      by_cases e : i = d
      · subst i
        have := protect pi
        omega
      have b := sum_erase_add (s := Bᶜ) (fun j => (N j v).card) (mem_compl.mpr m)
      have c := single_le_sum (f := fun j => (N j v).card) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨e,mem_compl.mpr miss⟩ : i ∈ (Bᶜ).erase d)
      omega
  · exact fun f => ⟨univ,fun i _ => f i,by simpa using tot⟩

end E743.Slide

namespace E743.Frozen
open Finset

/-- For each internal node b counts internal children, l counts leaf children.
A terminal node has b=0. -/
theorem localExcess (b l : ℕ) (branch : 1 ≤ b + l) (terminal : b = 0 → 2 ≤ l) :
    (b + l - 1) + (if b = 0 then 1 else 0) = l + (b - 1) ∧
    2 * (if b = 0 then 1 else 0) ≤ l := by
  split <;> omega

/-- Sum of positive branching in a forest with s components. -/
theorem forest {I : Type} (U : Finset I) (b : I → ℕ) (s : ℕ)
    (edges : (∑ i ∈ U, b i) + s = U.card) :
    (∑ i ∈ U, if b i = 0 then 1 else 0 : ℕ) = s + ∑ i ∈ U, (b i - 1) := by
  have eq : (∑ i ∈ U, b i) + (∑ i ∈ U, if b i = 0 then 1 else 0 : ℕ) =
      (∑ _i ∈ U, 1 : ℕ) + ∑ i ∈ U, (b i - 1) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> omega
  simp only [sum_const, smul_eq_mul, mul_one] at eq
  omega

/-- At a donor site: a terminal consumes at least two distinct outer edges.
Saturation at the wrong parity costs at least one branch. -/
theorem site (m f h l c : ℕ) (cap : 2*h ≤ l) (avail : l ≤ f)
    (deg : ∃ j, m + h = l + c + 2*j) :
    h ≤ f/2 ∧ (f%2 = 0 → m%2 ≠ (f/2)%2 → h ≤ f/2 - 1 + c) := by
  obtain ⟨j,a⟩ := deg; omega

theorem outsideSite (m t k l c j : ℕ) (a : l ≤ t)
    (b : m-1+k = l+c+2*j) : (m-1+k+t)%2 + l ≤ t+c := by omega

/-- The inequalities below are necessary for a blocked prefix.
The derivation from actual trees is in the accompanying proof. -/
def Bound (m t : ℕ) : Prop :=
  let f := m-2-t
  let e := if m % 2 = 0 then 2 else 0
  let k := f/2
  let P := 2*((m-1+t)%2) + (f-2)*((m+t)%2)
  2 ≤ f ∧ m-2+e ≤ t*k ∧
  P + 2*(m-2+e) ≤ t*f ∧
  (f%2 = 0 → m%2 ≠ k%2 → m-2+e ≤ t*(k-1))

theorem aggregate (m t f e k P H L C D F : ℕ)
    (sz : f = m-2-t) (free : 2 ≤ f)
    (par : e = if m%2 = 0 then 2 else 0)
    (half : k = f/2)
    (outer : P = 2*((m-1+t)%2)+(f-2)*((m+t)%2))
    (trees : H = m-2+C) (cost : e+D+F ≤ C)
    (pair : 2*H ≤ L) (cut : P+L ≤ t*f+F)
    (cap : H ≤ t*k)
    (odd : f%2 = 0 → m%2 ≠ k%2 → H ≤ t*(k-1)+D) :
    Bound m t := by
  unfold Bound
  dsimp only
  rw [← sz, ← par, ← half, ← outer]
  exact ⟨free,by omega,by omega,fun hf hm => by specialize odd hf hm; omega⟩

instance (m t : ℕ) : Decidable (Bound m t) := by unfold Bound; infer_instance

theorem firstRange {m t : ℕ} (b : Bound m t) : 13 ≤ m := by
  have a : ∀ x y : Fin 13, ¬ Bound x.val y.val := by decide
  by_contra! h
  have f : 2 ≤ m-2-t := b.1
  exact a ⟨m,h⟩ ⟨t,by omega⟩ b

/-- The three possible cardinalities at the first unexcluded order. -/
theorem nextRange {t : ℕ} (b : Bound 13 t) : t = 4 ∨ t = 5 ∨ t = 6 := by
  have a : ∀ y : Fin 13, Bound 13 y.val → y.val = 4 ∨ y.val = 5 ∨ y.val = 6 := by decide
  have f : 2 ≤ 13-2-t := b.1
  exact a ⟨t,by omega⟩ b
end E743.Frozen

namespace E743.Wheel
open Finset

/-- Antipodes in the finite part of a cycle are at reverse indices.
The clockwise distance from j to its reverse is the odd value 2h-1-2j
or, in reverse order, the even value 2j+2. -/
theorem distance {h d : ℕ} (pos : 0 < d) (le : d ≤ 2*h) :
    ∃ j < h, d = 2*h-1-2*j ∨ d = 2*j+2 := by
  by_cases k : d%2 = 0
  · exact ⟨d/2-1,by omega,Or.inr (by omega)⟩
  exact ⟨h-1-d/2,by omega,Or.inl (by omega)⟩

theorem offset {h l a b : ℕ} (pos : 1 ≤ l) (long : l ≤ h)
    (left : 2*a ≤ l) (right : 2*b ≤ 2*h+1-l) :
    0 < l-a+b ∧ l-a+b ≤ 2*h := by omega

/-- Distinct residues modulo h give disjoint antipodal pairs. -/
theorem disjoint {h x y : ℕ} (ne : x%h ≠ y%h) (i j : ℕ) :
    x+i*h ≠ y+j*h := by
  intro eq
  have t := congrArg (fun z => z%h) eq
  simp only [Nat.add_mul_mod_self_right] at t
  exact ne t

/-- Adding a distinguished weight one closes all gaps for weights at most two. -/
theorem interval {I : Type} (w : I → ℕ) (B : Finset I)
    (cap : ∀ i ∈ B, w i ≤ 2) (q : ℕ) (bound : q ≤ (∑ i ∈ B, w i) + 1) :
    ∃ A ⊆ B, ∃ u ≤ 1, (∑ i ∈ A, w i) + u = q := by
  classical
  induction B using Finset.induction_on generalizing q with
  | empty =>
    simp at bound
    exact ⟨∅,Subset.rfl,q,bound,by simp⟩
  | @insert i B hi ih =>
    rw [sum_insert hi] at bound
    have less := ih (fun j hj => cap j (mem_insert_of_mem hj))
    by_cases cut : q ≤ (∑ j ∈ B, w j) + 1
    · obtain ⟨A,hA,u,hu,e⟩ := less q cut
      exact ⟨A,hA.trans (subset_insert i B),u,hu,e⟩
    have small := cap i (mem_insert_self i B)
    obtain ⟨A,hA,u,hu,e⟩ := less (q-w i) (by omega)
    refine ⟨insert i A,insert_subset_insert i hA,u,hu,?_⟩
    rw [sum_insert (fun a => hi (hA a))]
    omega
end E743.Wheel

namespace E743.Rematch
open Finset
private def sample (b : Bool) : Finset (Fin 4) :=
  if b then {2,3} else {0,2}

/-- Orbits of the two rooted paths in the four-vertex example. -/
theorem joint :
    SDR (trim sample {false} ∅ 0 3) ∧ SDR (trim sample ∅ {true} 0 3) ∧
    ¬ SDR (trim sample {false} {true} 0 3) := by
  constructor
  · refine ⟨fun b => if b then 3 else 2,?_,?_⟩
    · intro i j h; cases i <;> cases j <;> simp_all
    · intro i; cases i <;> simp [trim,sample]
  constructor
  · refine ⟨fun b => if b then 2 else 0,?_,?_⟩
    · intro i j h; cases i <;> cases j <;> simp_all
    · intro i; cases i <;> simp [trim,sample]
  rintro ⟨f,h,q⟩
  have a := q false
  have b := q true
  simp [trim,sample] at a b
  have c := h (show f false = f true by grind)
  contradiction
end E743.Rematch

/-
Erdős 743, P7. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Written arguments beyond the declarations. No general solution of either H.
Dependencies in this folder: Residual.lean from 8a110a896e56, Marked.lean,
Rank.lean and their imports. See E743.Donor in Marked.lean for edge geometry.

B. A marked prefix consists of cores of orders 3,...,m in K_m. Each comes
from deleting one leaf of an original tree and marking its neighbour.
Marks have distinct images. Include the unused edge r as an unmarked row.
We append the tree with centres at distance two, with a,b positive short
leaves, a+b=m-1. Delete one leaf on the x side and mark the new vertex x.
At an old pivot p choose a donor row d with leaf z at p, not marked at z
in d. Move z to x in d, then swap x,p in selected rows avoiding the row
marking p. Row d may be selected. Only the edge px joins the two copies
of p in the moved rows (it belongs to d). Both pz,xz are free, and for
each remaining old w exactly one of pw,xw is free, pw precisely when the
old owner was selected. Thus the new core fits iff the selected degrees
at p sum to q plus the indicator for d selected, q=a or b according to
the side kept intact. Drop the transformed r afterwards. This is an
equivalence for this construction, with the old marks staying put.

Fixed images and pruning. Root lists are the orbits under automorphisms
of each unrooted core since two embeddings onto the same image differ
by such an automorphism. Apply compat with D the donor if marked and B
the selected marked rows. Hall can fail only as in twoSites. In K4 take
12 / 03 23 / 01 02 13 and root lists {0,2},{2,3}. The chain 0->3->1
needs to avoid 0 in the first and 3 in the second list. Either exclusion
alone is possible, together they force 2 twice. See joint.

Unit side. Assume no direct extension for a=1 under one fixed marking.
Write D for parents of mobile leaves in nonunit rows. Mobile means not
the mark of that row. By payOne, no such leaf belongs to D or to the
endpoints U of r, and D misses U (use r as payer or donor). Every vertex
of D or U is marked by payFull, since q=m-2 is also an option.
Set F=V minus (D union U), t=|D|, f=|F|, s=m-2=t+f. At least two vertices
are free of marks, both in F. If all markings fail, each leaf at a vertex
of U must be marked in its row, and the same holds for every leaf whose
parent belongs to U. These are forced pairs, stronger than saturation.

Orient each original away from its removed leaf. At each internal node
let b count internal children and l leaf children (mobile leaves). A
terminal node b=0 has l>=2: if l=1 its degree is two, and it cannot
be the parent of the deleted leaf since originals have order at least
four. It would pay one itself. Let H count terminals and C sum (b-1)_+
over all occurrences. The internal forest has s components, so H=s+C.
Write L for the mobile leaf total, and C_D,C_F,C_U for the corresponding
parts of C at vertices of the host. In each row an internal vertex has
degree 1+b+l in the original, counted also when its core image is a
marked leaf. Its excess above two is l+(b-1)_+-[b=0].

Sum original degrees at each host position, counting the removed edge
at the parent. This gives m-1+[marked]-[in U]. Modulo two this equals
the sum of internal excesses plus the mobile leaves arriving there.
At U this is m-1, so C_U >= e, where e=2 for even m and 0 otherwise.
At v in D, let h_v count terminals and l_v count mobile children there.
We have 2h_v <= l_v <= f by distinct edges. Further m+h_v is congruent
to l_v+C_v mod 2. Thus h_v <= k=floor(f/2), and if f even and m,k of
opposite parity, saturation h_v=k costs C_v>=1. At w in F the number
of arriving leaves is at most t. Each mismatch between t and m-1+[marked]
costs one unused cut edge or a unit of C_w. Exactly two w have no mark.
Hence P+L <= tf+C_F, with P as in Frozen.Bound. Also L>=2H.
Apply Frozen.aggregate with D,F arguments C_D,C_F. Frozen.firstRange
and nextRange imply failure requires m>=13 and at m=13 only t=4,5,6.
This is a theorem about all marked prefixes for m<=12, not all families
without the prefix hypothesis. For any even m, C<2 also suffices.

Global change of pruning. For ODD m=2h+1 every list of paths of lengths
2,...,2h with arbitrary prescribed root positions admits a marked packing.
This statement and the following constructions are written proofs.
Use the h Walecki cycles on infinity and Z/(2h) obtained by translating
the sequence W=(0,-1,1,-2,2,...,h-1,h) by i=0,...,h-1 and closing via
infinity. Adjacent sums on the finite part alternate between -1 and 0.
They exhaust those two sum classes (h and h-1 edges); translations cover
all sums. The neighbours of infinity partition the residues.

Pair lengths l and m-l for 2<=l<=h, and leave lengths 1,m-1 together.
In each ordinary pair orient the two paths so the desired offsets a,b
from their starts are at most half their respective lengths. Traverse
both successively around one cycle. The marks are at forward distance
d=l-a+b in [1,2h]. In W, vertices in reverse positions are antipodal
(mod 2h). As j runs from 0 to h-1 the clockwise distances between these
paired positions in both directions are 2h-1-2j and 2j+2. Pick positions
realizing d and start the first path a steps before the first position.
This fixes a residue c_l modulo h for the mark pair before translation.

Assign these h-1 pairs to distinct cycles i with i+c_l distinct mod h.
This follows from Marshall Hall Jr., A combinatorial problem on abelian
groups, Proc. AMS 3 (1952), 584-587: append a dummy difference to make
the sum zero in Z/h, then take the permutation having that multiset of
differences. Match equal differences arbitrarily. The unused cycle can
start its length m-1 path anywhere to place its single mark at a residue
from the unused antipodal pair. Its closing edge is r. This covers h=1.
For EVEN m=2h, if all marks are next to one end, split the translated
finite W paths at lengths 1,...,h-1, keeping one whole. Mark the second
vertex from each outer end (omit the length-one piece and use just one
end of the whole path). These positions i-1 and i+h-1 are all distinct.

Any such all-path marked base allows ALL a,b. For m>=4 take a support p
of a leaf in the longest path, with both unmarked in that row. One of the
two disjoint end pairs works. The discounted donor weight one and other
weights at most two realize every sum up to their total by Wheel.interval.
After protection this total is at least m-4, enough for min(a,b) if m>=6.
For m=4,5 the donor alone pays one. For m=5 and target two a shortfall
requires a protected row of degree two at p. It is a shorter path of
order 3 or 4 marked at p, so use its mobile leaf and transfer only the
longest row (weight two). For m=3 use the two-edge row unless marked
in the middle, in which case an unmarked endpoint of r pays the full
target with r as donor.

Consequently if all originals of a prefix have <=3 leaves, the unit
extension always works assuming a marked prefix exists. If some original
has two degree-two leaf supports, one survives any pruning unmarked
and pays one. Otherwise each original is a three-armed tree with two
short arms (including K1,3). Prune a short arm to get the next-to-end
path marks above, even if a previous base was frozen. This also gives
unconditional extensions for all a,b in this last subclass. For odd m
the larger class of all originals prunable to paths works unconditionally.
The final unpruning step is the one in Marked.lean. Neither the Walecki
argument nor the translation of the forest counts is claimed formal here.
-/
