import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Basic

/-!
# Erdős 743 P2: an obstruction to pair descent, and a switch lemma

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Context: @PanPapag
#163146, @davmy #1128883, @minimumnz #2537794. Related work in this
project: E743-004 to E743-006, L818–L820, B371 and RI02–03.
This is not a proof or a disproof of the original conjecture.

## Counterexample (mathematical argument with a kernel-checked finite test)

Delete a leaf from each prescribed tree. In K7 take these edge-disjoint
cores of orders 2 through 7, with their allowable parent orbits:
* 34                            {3,4}
* 06 56                         {6}
* 13 14 15                      {3,4,5}
* 12 23 24 35                   {5}
* 16 25 36 45 46                {6}
* 01 02 03 04 05 26             {6}

Each row is a tree: an edge, a path, a star, a star with one arm extended,
a three-armed spider of lengths 1,1,3, and a star with one arm extended.
Reattach one new pendant leaf at a listed vertex to define each original
tree. The omitted singleton of T2 is free. The six rows can attain four
different marks and no more. Thus their optimal deficiency is 2.

No repartition of two rows with fixed union and unchanged rooted types
decreases it. Rows 3,6,7 (indexed by order) force the same vertex. A pair
missing those three orders cannot help. For every other pair the finite
test below splits its entire union in every way with prescribed edge counts.
Every legal rooted image must preserve its degree histogram and the root
degree. In orders 5 and 7 its root must also be adjacent to a degree-two
vertex. These necessary tests alone exclude every new mark 0,1,2. Indeed,
the base-8 digits of the sum of endpoint codes count incident edges, and
the base-8 digits of the signature count vertices of each degree. There
are only seven vertices. No digit carries. The recursion chooses one of
the two parts for each edge with separate quotas. The formal claims
initial and locked concern the executable tests. The translation to tree
packing and the following infinite extension are written arguments.

For every larger host append stars in order: row k has new centre k-1,
all earlier vertices as leaves and a distinguished leaf. These stars can
take distinct unused marks successively, so the deficiency stays two.
The new largest original tree is neither a star nor a path. A pair of
old rows gains no available vertex. A pair avoiding rows 3,6,7 leaves
the triple collision. A star of order k >= 8 paired with one of those
three rows must keep its centre: all other degrees in the union are at
most 1+5 < k-1. Thus it keeps its entire edge set. This proves an infinite
family of local traps in the second outstanding case.

A neutral move exchanges 34 and 24 in rows 2,5. Next exchange 15 and 16
in rows 4,6. Now 4,6,3,1,5,6 are allowable marks. Alternatively, repartition
rows 2,3,7 alone as [03], [26 56], [01 02 04 05 06 34].

## Switch lemma

Let M and Q be the least and greatest maximizers of Hall deficiency.
For x in N(M), y outside N(Q), link the rows owning xz and yz for
each other vertex z. Swap x,y in all rows of a union of components.
Every core keeps its rooted shape and every edge is still used once:
xz and yz either exchange owners or both keep them. If two occurrences
of x among lists of M are on opposite sides, then both x and y occur
in the new union for M. Theorem splitSupport shows a strict decrease.
The assertion for the lists is formal. Existence of an appropriate
component, possibly after neutral moves, is open.
-/

/-!
Erdős 743 P2, @rafajero. General list results, not a proof of the conjecture.
The least maximum-deficiency block generalizes the LKS-59 deletion rule.
See also B371 and the E743.Reserve pair criterion.
-/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (L : I → Finset V)
def val (S : Finset I) : ℤ := (S.card : ℤ) - (S.biUnion L).card
def Peak (U S : Finset I) : Prop := S ⊆ U ∧ ∀ T ⊆ U, val L T ≤ val L S
def Block (U M : Finset I) : Prop := Peak L U M ∧ ∀ S, Peak L U S → M ⊆ S
variable {U M S T : Finset I}

theorem supermod (S T : Finset I) :
    val L S + val L T ≤ val L (S ∩ T) + val L (S ∪ T) := by
  have sub : (S ∩ T).biUnion L ⊆ S.biUnion L ∩ T.biUnion L :=
    subset_inter (biUnion_subset_biUnion_of_subset_left L inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left L inter_subset_right)
  have := card_le_card sub
  have := card_union_add_card_inter S T
  have := card_union_add_card_inter (S.biUnion L) (T.biUnion L)
  unfold val
  rw [union_biUnion]
  omega

theorem closed (a : Peak L U S) (b : Peak L U T) :
    Peak L U (S ∩ T) ∧ Peak L U (S ∪ T) := by
  have i : S ∩ T ⊆ U := inter_subset_left.trans a.1
  have u := union_subset a.1 b.1
  have := supermod L S T
  have := a.2 _ i
  have := b.2 _ u
  constructor
  · exact ⟨i,fun X h => by have := a.2 X h; omega⟩
  · exact ⟨u,fun X h => by have := b.2 X h; omega⟩

omit [DecidableEq I] in
theorem peakExists (U : Finset I) : ∃ S, Peak L U S := by
  obtain ⟨S,h,k⟩ := exists_max_image U.powerset (val L) ⟨U,mem_powerset.mpr (by rfl)⟩
  exact ⟨S,mem_powerset.mp h,fun T ht => k T (mem_powerset.mpr ht)⟩

theorem uniqueBlock (U : Finset I) : ∃! M, Block L U M := by
  classical
  let F := U.powerset.filter (Peak L U)
  have mem (A : Finset I) : A ∈ F ↔ Peak L U A :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩⟩
  obtain ⟨S,h⟩ := peakExists L U
  obtain ⟨X,hx,lo⟩ := exists_min_image F card ⟨S,(mem S).mpr h⟩
  have p := (mem X).mp hx
  have least : Block L U X := by
    refine ⟨p,fun A ha => ?_⟩
    have eq := eq_of_subset_of_card_le inter_subset_left (lo _ ((mem _).mpr (closed L p ha).1))
    exact eq ▸ (inter_subset_right : X ∩ A ⊆ A)
  exact ⟨X,least,fun Y hY => Subset.antisymm (hY.2 X p) (least.2 Y hY.1)⟩

omit [DecidableEq I] in
theorem strict (b : Block L U M) (h : S ⊆ U) (miss : ¬ M ⊆ S) :
    val L S < val L M := by
  exact lt_of_not_ge fun e => miss (b.2 S ⟨h,fun A ha => (b.1.2 A ha).trans e⟩)

omit [DecidableEq I] in
theorem positive (h : 0 < val L M) : M.Nonempty := by
  by_contra w
  rw [not_nonempty_iff_eq_empty.mp w] at h
  simp [val] at h

theorem loss (b : Block L U M) (h : S ⊂ M) :
    (M.biUnion L \ S.biUnion L).card < (M \ S).card := by
  have e := strict L b (h.1.trans b.1.1) h.2
  rw [card_sdiff_of_subset (biUnion_subset_biUnion_of_subset_left L h.1),
    card_sdiff_of_subset h.1]
  unfold val at e
  have := card_lt_card h
  omega

theorem redundant (b : Block L U M) {i : I} (hi : i ∈ M) :
    (M.erase i).biUnion L = M.biUnion L := by
  have h := loss L b (erase_ssubset hi)
  have s := biUnion_subset_biUnion_of_subset_left L (erase_subset i M)
  rw [card_sdiff_of_subset s,card_sdiff_of_subset (erase_subset i M),card_erase_of_mem hi] at h
  exact eq_of_subset_of_card_le s (by omega)

theorem repeated (b : Block L U M) {i : I} (hi : i ∈ M) {v : V} (hv : v ∈ L i) :
    ∃ j ∈ M, j ≠ i ∧ v ∈ L j := by
  have e : v ∈ M.biUnion L := mem_biUnion.mpr ⟨i,hi,hv⟩
  rw [← redundant L b hi] at e
  obtain ⟨j,hj,vj⟩ := mem_biUnion.mp e
  exact ⟨j,(mem_erase.mp hj).2,(mem_erase.mp hj).1,vj⟩

theorem mustTouch (b : Block L U M) (K : I → Finset V) (D : Finset I)
    (same : ∀ i ∈ U, i ∉ D → K i = L i)
    (better : ∀ S ⊆ U, val K S < val L M) : (M ∩ D).Nonempty := by
  by_contra bad
  have eq : M.biUnion K = M.biUnion L := biUnion_congr rfl fun i hi =>
    same i (b.1.1 hi) fun hd => bad ⟨i,mem_inter.mpr ⟨hi,hd⟩⟩
  have w := better M b.1.1
  unfold val at w
  rw [eq] at w
  exact (lt_irrefl _ w)

theorem residual (b : Block L U M) {D : Finset I} (hit : (M ∩ D).Nonempty)
    (p : Peak L (U \ D) S) :
    val L M - D.card ≤ val L S ∧ val L S < val L M := by
  have sub : M \ D ⊆ U \ D := sdiff_subset_sdiff b.1.1 (by rfl)
  obtain ⟨i,h⟩ := hit
  refine ⟨?_,strict L b (p.1.trans sdiff_subset) fun w =>
    (mem_sdiff.mp (p.1 (w (mem_inter.mp h).1))).2 (mem_inter.mp h).2⟩
  have := p.2 _ sub
  have := card_sdiff_add_card_inter M D
  have := card_le_card (inter_subset_right : M ∩ D ⊆ D)
  have := card_le_card (biUnion_subset_biUnion_of_subset_left L (sdiff_subset : M \ D ⊆ M))
  unfold val at *
  omega

theorem twoValues (b : Block L U M) {D : Finset I} (hit : (M ∩ D).Nonempty)
    (two : D.card = 2) (p : Peak L (U \ D) S) :
    val L S = val L M - 1 ∨ val L S = val L M - 2 := by
  have := residual L b hit p
  omega
end E743.Cut

/-!
Erdős 743 P2, @rafajero. Two exact critical levels for the improved bound.
The family K is the proposed family after a replacement. R is unchanged.
-/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (K : I → Finset V) {R : Finset I} {i j : I} {d : ℤ}

theorem extend (R : Finset I) (i : I) (P : Finset I → Prop) :
    (∀ X ⊆ insert i R, P X) ↔ (∀ S ⊆ R, P S) ∧ (∀ S ⊆ R, P (insert i S)) := by
  constructor
  · intro h
    exact ⟨fun _ a => h _ (a.trans (subset_insert _ _)),fun _ a => h _ (insert_subset_insert i a)⟩
  · rintro ⟨a,b⟩ X h
    by_cases e : i ∈ X
    · rw [← insert_erase e]
      exact b _ (fun x hx => (mem_insert.mp (h (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1)
    · exact a X fun x hx => (mem_insert.mp (h hx)).resolve_left fun eq => e (eq ▸ hx)

theorem growth (S : Finset I) (h : i ∉ S) :
    val K (insert i S) = val K S + 1 - ((K i \ S.biUnion K).card : ℤ) := by
  unfold val
  rw [card_insert_of_notMem h,biUnion_insert]
  have := card_sdiff_add_card_inter (K i) (S.biUnion K)
  have := card_union_add_card_inter (K i) (S.biUnion K)
  omega

theorem growthTwo (S : Finset I) (hi : i ∉ S) (hj : j ∉ S) (ne : i ≠ j) :
    val K (insert i (insert j S)) =
      val K S + 2 - (((K i ∪ K j) \ S.biUnion K).card : ℤ) := by
  unfold val
  rw [card_insert_of_notMem (by simp [hi,ne]),card_insert_of_notMem hj,
    biUnion_insert,biUnion_insert,← union_assoc]
  have := card_sdiff_add_card_inter (K i ∪ K j) (S.biUnion K)
  have := card_union_add_card_inter (K i ∪ K j) (S.biUnion K)
  omega

def Test (K : I → Finset V) (i j : I) (d : ℤ) (S : Finset I) : Prop :=
  (val K S = d - 1 → 1 ≤ (K i \ S.biUnion K).card ∧ 1 ≤ (K j \ S.biUnion K).card ∧
    2 ≤ ((K i ∪ K j) \ S.biUnion K).card) ∧
  (val K S = d - 2 → 1 ≤ ((K i ∪ K j) \ S.biUnion K).card)

theorem levels (hi : i ∉ R) (hj : j ∉ R) (ne : i ≠ j)
    (low : ∀ S ⊆ R, val K S < d) :
    (∀ X ⊆ insert i (insert j R), val K X < d) ↔ ∀ S ⊆ R, Test K i j d S := by
  rw [extend,extend,extend]
  constructor
  · rintro ⟨⟨_,b⟩,a,c⟩ S h
    have ai := a S h
    have bj := b S h
    have both := c S h
    have u : i ∉ S := fun e => hi (h e)
    have v : j ∉ S := fun e => hj (h e)
    rw [growth K S u] at ai
    rw [growth K S v] at bj
    rw [growthTwo K S u v ne] at both
    unfold Test
    omega
  · intro t
    refine ⟨⟨low,?_⟩,?_,?_⟩
    · intro S h
      rw [growth K S (fun e => hj (h e))]
      have := low S h
      have := (t S h).1
      omega
    · intro S h
      rw [growth K S (fun e => hi (h e))]
      have := low S h
      have := (t S h).1
      omega
    · intro S h
      rw [growthTwo K S (fun e => hi (h e)) (fun e => hj (h e)) ne]
      have := low S h
      have w := t S h
      unfold Test at w
      omega

theorem largest (R : Finset I) :
    ∃ P, Peak K R P ∧ ∀ S, Peak K R S → S ⊆ P := by
  classical
  let F := R.powerset.filter (Peak K R)
  have mem (A : Finset I) : A ∈ F ↔ Peak K R A :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩⟩
  obtain ⟨S,h⟩ := peakExists K R
  obtain ⟨X,hx,up⟩ := exists_max_image F card ⟨S,(mem S).mpr h⟩
  have p := (mem X).mp hx
  refine ⟨X,p,fun A ha => ?_⟩
  have eq := eq_of_subset_of_card_le subset_union_left (up _ ((mem _).mpr (closed K p ha).2))
  exact eq.symm ▸ (subset_union_right : A ⊆ X ∪ A)

theorem singleCut (hi : i ∉ R) (hj : j ∉ R) (ne : i ≠ j)
    {P : Finset I} (p : Peak K R P) (big : ∀ S, Peak K R S → S ⊆ P)
    (e : val K P = d - 2) :
    (∀ X ⊆ insert i (insert j R), val K X < d) ↔
      1 ≤ ((K i ∪ K j) \ P.biUnion K).card := by
  rw [levels K hi hj ne (fun S h => by have := p.2 _ h; omega)]
  constructor
  · exact fun h => (h P p.1).2 e
  · intro a S h
    have := p.2 _ h
    refine ⟨fun _ => by omega,fun eq => ?_⟩
    have sub := big S ⟨h,fun T ht => by have := p.2 _ ht; omega⟩
    exact a.trans (card_le_card (sdiff_subset_sdiff (by rfl)
      (biUnion_subset_biUnion_of_subset_left K sub)))
end E743.Cut

/-!
Erdős 743 P2, @rafajero. A transfer may consume the donated vertex in
other lists. The criterion works simultaneously for all Hall cuts.
-/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (L K : I → Finset V) {U M Q : Finset I} {i : I} {y : V}
theorem outside (b : Block L U M) (_q : Peak L U Q)
    (big : ∀ A, Peak L U A → A ⊆ Q) (hi : i ∈ M)
    (out : y ∉ Q.biUnion L) {S : Finset I} (sub : S ⊆ U)
    (miss : i ∉ S) (hy : y ∈ S.biUnion L) :
    val L S ≤ val L M - 2 := by
  have low := strict L b (inter_subset_right.trans b.1.1 : S ∩ M ⊆ U)
    fun h => miss (mem_inter.mp (h hi)).1
  have up : val L (S ∪ M) < val L M := by
    apply lt_of_not_ge
    intro he
    have p : Peak L U (S ∪ M) :=
      ⟨union_subset sub b.1.1,fun T ht => (b.1.2 _ ht).trans he⟩
    exact out (biUnion_subset_biUnion_of_subset_left L
      (subset_union_left.trans (big _ p)) hy)
  have := supermod L S M
  omega

theorem transfer (b : Block L U M) (q : Peak L U Q)
    (big : ∀ A, Peak L U A → A ⊆ Q) (hi : i ∈ M)
    (out : y ∉ Q.biUnion L) (gain : y ∈ K i)
    (donate : ∀ j ∈ U, j ≠ i → ∀ v ∈ L j, v ≠ y → v ∈ K j) :
    ∀ X ⊆ U, val K X < val L M := by
  have aux (S : Finset I) (h : S ⊆ U) (miss : i ∉ S) :
      val K S < val L M ∧ val K (insert i S) < val L M := by
    have lo := strict L b h (fun a => miss (a hi))
    have sub : S.biUnion L ⊆ insert y (S.biUnion K) := by
      intro v hv
      by_cases e : v = y
      · exact mem_insert.mpr (.inl e)
      obtain ⟨j,hj,w⟩ := mem_biUnion.mp hv
      exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨j,hj,
        donate j (h hj) (fun he => miss (he ▸ hj)) v w e⟩))
    have add : insert y (S.biUnion L) ⊆ K i ∪ S.biUnion K := by
      intro v hv
      rcases mem_insert.mp hv with rfl|e
      · exact mem_union_left _ gain
      rcases mem_insert.mp (sub e) with rfl|hv'
      · exact mem_union_left _ gain
      exact mem_union_right _ hv'
    have sz := card_le_card add
    unfold val at lo ⊢
    rw [card_insert_of_notMem miss,biUnion_insert]
    by_cases e : y ∈ S.biUnion L
    · have gap := outside L b q big hi out h miss e
      unfold val at gap
      have := (card_le_card sub).trans (card_insert_le _ _)
      have := card_le_card (subset_insert y (S.biUnion L))
      omega
    · rw [card_insert_of_notMem e] at sz
      have lower : S.biUnion L ⊆ S.biUnion K := by
        intro v hv
        exact (mem_insert.mp (sub hv)).resolve_left (fun w => e (w ▸ hv))
      have := card_le_card lower
      omega
  intro X h
  by_cases a : i ∈ X
  · have e := (aux (X.erase i) ((erase_subset i X).trans h) (notMem_erase _ _)).2
    rwa [insert_erase a] at e
  exact (aux X h a).1

theorem singleIff (b : Block L U M) (q : Peak L U Q)
    (big : ∀ A, Peak L U A → A ⊆ Q) (hi : i ∈ M)
    (same : ∀ j ∈ U, j ≠ i → K j = L j) :
    (∀ X ⊆ U, val K X < val L M) ↔ ∃ v ∈ K i, v ∉ Q.biUnion L := by
  constructor
  · intro h
    by_contra bad
    have sub : Q.biUnion K ⊆ Q.biUnion L := by
      intro v hv
      obtain ⟨j,hj,e⟩ := mem_biUnion.mp hv
      by_cases eq : j = i
      · exact by_contra fun n => bad ⟨v,eq ▸ e,n⟩
      rw [same j (q.1 hj) eq] at e
      exact mem_biUnion.mpr ⟨j,hj,e⟩
    have := card_le_card sub
    have := h Q q.1
    have := q.2 M b.1.1
    unfold val at *
    omega
  · rintro ⟨v,hv,n⟩
    exact transfer L K b q big hi n hv fun j hj ne a ha _ => (same j hj ne).symm ▸ ha
end E743.Cut

/-!
Simultaneous two-label switches on any subfamily. The graph condition
for using a set of cores is discussed in the accompanying note.
-/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (L K : I → Finset V) {U M Q : Finset I} {x y : V}

theorem splitSupport (b : Block L U M) (q : Peak L U Q)
    (big : ∀ A, Peak L U A → A ⊆ Q)
    (out : y ∉ Q.biUnion L)
    (left : x ∈ M.biUnion K) (right : y ∈ M.biUnion K)
    (keep : ∀ i ∈ U, ∀ z ∈ L i, z ≠ x → z ≠ y → z ∈ K i)
    (move : ∀ i ∈ U, x ∈ L i → x ∈ K i ∨ y ∈ K i) :
    ∀ S ⊆ U, val K S < val L M := by
  intro S hs
  let A := S.biUnion L
  let B := S.biUnion K
  have keepS (z : V) (h : z ∈ A) (a : z ≠ x) (c : z ≠ y) : z ∈ B := by
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,hi,keep i (hs hi) z e a c⟩
  have moved (h : x ∈ A) : x ∈ B ∨ y ∈ B := by
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
    rcases move i (hs hi) e with t|t
    · exact .inl (mem_biUnion.mpr ⟨i,hi,t⟩)
    · exact .inr (mem_biUnion.mpr ⟨i,hi,t⟩)
  have control (h : x ∈ B) : A ⊆ insert y B := by
    intro z hz
    by_cases e : z = x
    · exact mem_insert.mpr (.inr (e.symm ▸ h))
    by_cases f : z = y
    · exact mem_insert.mpr (.inl f)
    exact mem_insert.mpr (.inr (keepS z hz e f))
  have bound (h : y ∈ B ∨ x ∉ A) : A ⊆ insert x B ∨ A ⊆ insert y B := by
    rcases h with h|h
    · left
      intro z hz
      by_cases e : z = x
      · exact mem_insert.mpr (.inl e)
      by_cases f : z = y
      · exact mem_insert.mpr (.inr (f.symm ▸ h))
      exact mem_insert.mpr (.inr (keepS z hz e f))
    · right
      intro z hz
      by_cases f : z = y
      · exact mem_insert.mpr (.inl f)
      exact mem_insert.mpr (.inr (keepS z hz (fun e => h (e ▸ hz)) f))
  have weak : A.card ≤ B.card + 1 := by
    suffices A ⊆ insert x B ∨ A ⊆ insert y B by
      rcases this with h|h <;> exact (card_le_card h).trans (card_insert_le _ _)
    by_cases h : x ∈ A
    · rcases moved h with e|e
      · exact .inr (control e)
      exact bound (.inl e)
    exact bound (.inr h)
  have strong (h : y ∉ A) : A.card ≤ B.card := by
    by_cases e : x ∈ A
    · rcases moved e with ex|ey
      · exact card_le_card fun z hz => (mem_insert.mp (control ex hz)).resolve_left
          fun a => h (a ▸ hz)
      have sub : insert y (A.erase x) ⊆ B := by
        refine insert_subset ey ?_
        intro z hz
        obtain ⟨ne,ha⟩ := mem_erase.mp hz
        exact keepS z ha ne fun a => h (a ▸ ha)
      have := card_le_card sub
      rw [card_insert_of_notMem (fun h' => h (mem_erase.mp h').2),card_erase_of_mem e] at this
      omega
    exact card_le_card fun z hz => keepS z hz (fun a => e (a ▸ hz)) (fun a => h (a ▸ hz))
  change (S.card : ℤ) - B.card < val L M
  by_cases allM : M ⊆ S
  · have sub := biUnion_subset_biUnion_of_subset_left K allM
    have ab : A ⊆ B := fun _ hz => (mem_insert.mp (control (sub left) hz)).elim
      (fun eq => eq.symm ▸ sub right) id
    have le := b.1.2 S hs
    change (S.card : ℤ) - A.card ≤ val L M at le
    by_cases h : y ∈ A
    · have lt : (S.card : ℤ) - A.card < val L M := by
        refine lt_of_not_ge fun e => out (biUnion_subset_biUnion_of_subset_left L
          (big S ⟨hs,fun T ht => (b.1.2 T ht).trans e⟩) h)
      have := card_le_card ab
      omega
    have := card_le_card (insert_subset (sub right) ab)
    rw [card_insert_of_notMem h] at this
    change A.card + 1 ≤ B.card at this
    omega
  · by_cases h : y ∈ A
    · obtain ⟨i,hi,miss⟩ := not_subset.mp allM
      have gap := outside L b q big hi out hs miss h
      change (S.card : ℤ) - A.card ≤ val L M - 2 at gap
      omega
    have lt := strict L b hs allM
    change (S.card : ℤ) - A.card < val L M at lt
    have := strong h
    omega
end E743.Cut

/-!
Erdős 743 P2, @rafajero. Finite certificate for the degree-profile
relaxation on the six cores in K7. This verifies the exhaustive Boolean
test, not the translation from SimpleGraph embeddings to profiles.
Edges uv are packed as 8*u+v with u<v. The distinguished root of each
of the long-armed stars C5 and C7 is the leaf next to the degree-two vertex.
-/
namespace E743.Barrier
abbrev Edges := List Nat
def base : List (Nat × Edges) :=
  [(2,[28]),(3,[6,46]),(4,[11,12,13]),(5,[10,19,20,29]),
   (6,[14,21,30,37,38]),(7,[1,2,3,4,5,22])]
def central (k : Nat) : Bool := k == 3 || k == 6 || k == 7
def verts := [0,1,2,3,4,5,6]
def code (e : Nat) := 8^(e/8) + 8^(e%8)
def deg (D v : Nat) := D / 8^v % 8
def signature (D : Nat) :=
  verts.foldl (fun z v => z + 8^(deg D v)) 0
def target (k : Nat) :=
  match k with
  | 2 => 5+2*8
  | 3 => 4+2*8+64
  | 4 => 3+3*8+512
  | 5 => 2+3*8+64+512
  | 6 => 1+3*8+2*64+512
  | _ => 5*8+64+32768
def possible (k D : Nat) (A : Edges) (v : Nat) : Bool :=
  if k == 3 then deg D v == 2 else
  if k == 6 then deg D v == 3 else
  deg D v == 1 && (!(k == 5 || k == 7) || A.any (fun e =>
    (e/8 == v && deg D (e%8) == 2) || (e%8 == v && deg D (e/8) == 2)))
def safe (a b da db : Nat) (A B : Edges) : Bool :=
  if signature da != target a then true else
  if signature db != target b then true else
  [0,1,2].all fun x => !(possible a da A x || possible b db B x)
def visit (a b : Nat) : Edges → Nat → Nat → Nat → Nat → Edges → Edges → Bool
  | [], k, l, da, db, A, B => k == 0 && l == 0 && safe a b da db A B
  | e::es, k, l, da, db, A, B =>
    (k == 0 || visit a b es (k-1) l (da+code e) db (e::A) B) &&
    (l == 0 || visit a b es k (l-1) da (db+code e) A (e::B))
def check (a b : Nat × Edges) : Bool :=
  if a.1 < b.1 && (central a.1 || central b.1) then
    visit a.1 b.1 (a.2 ++ b.2) (a.1-1) (b.1-1) 0 0 [] []
  else true

def valid : Bool :=
  let es := base.flatMap Prod.snd
  es.length == 21 && verts.all (fun u => verts.all (fun v =>
    u >= v || es.contains (8*u+v))) &&
  base.all fun (a,A) =>
    let D := A.foldl (fun z e => z+code e) 0
    signature D == target a && verts.any (possible a D A) &&
    verts.all fun v => !(possible a D A v) || (v >= 3 && (!central a || v == 6))
theorem initial : valid = true := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem locked : (base.all fun a => base.all (check a)) = true := by decide +kernel
end E743.Barrier
