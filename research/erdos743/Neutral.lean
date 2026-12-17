import PairDescent

/-!
# Erdős 743, P3. A Hall cut under partial transposition
Rafael Jerônimo de Lima e Silva (@rafajero), with Codex.
Requires PairDescent.lean at 627ef99842c92a2529a4d45c43b8382d00fa7622.
Partial results only. The extremal existence assertion is open.
-/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable {L K : I → Finset V} {U M Q S : Finset I} {x y : V}

def flip (x y z : V) := if z = x then y else if z = y then x else z

def change (L : I → Finset V) (p : I → Bool) (x y : V) (i : I) :=
  if p i then (L i).image (flip x y) else L i

def bonus (L : I → Finset V) (x y : V) (S : Finset I) : ℤ :=
  if x ∈ S.biUnion L ∧ y ∈ S.biUnion L then 1 else 0

omit [DecidableEq I] in
theorem twice (x y z : V) : flip x y (flip x y z) = z := by
  by_cases a : z = x
  · subst z
    simp [flip]
  by_cases b : z = y
  · subst z
    simp [flip,a]
  simp [flip,a,b]

omit [DecidableEq I] in
theorem membership (p : I → Bool) (i : I) (z : V) :
    z ∈ change L p x y i ↔ (if p i then flip x y z else z) ∈ L i := by
  cases h : p i
  · simp [change,h]
  simp only [change,h,if_true,mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rwa [twice]
  exact fun a => ⟨_,a,twice _ _ _⟩

omit [DecidableEq I] in
theorem score (neq : x ≠ y) (p : I → Bool) (S : Finset I) :
    val (change L p x y) S + bonus (change L p x y) x y S =
    val L S + bonus L x y S := by
  let A := S.biUnion L
  let B := S.biUnion (change L p x y)
  have lift (z : V) (u : z ∈ B) : z ∈ A ∨ flip x y z ∈ A := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp u
    rw [membership] at h
    split at h
    · exact .inr (mem_biUnion.mpr ⟨_,hi,h⟩)
    exact .inl (mem_biUnion.mpr ⟨_,hi,h⟩)
  have back (z : V) (u : z ∈ A) : z ∈ B ∨ flip x y z ∈ B := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp u
    cases e : p i
    · exact .inl (mem_biUnion.mpr ⟨_,hi,(membership p i z).mpr (by simpa [e])⟩)
    exact .inr (mem_biUnion.mpr ⟨_,hi,(membership p i _).mpr (by simpa [e,twice])⟩)
  have same : insert x (insert y A) = insert x (insert y B) := by
    ext z
    by_cases a : z = x
    · simp [a]
    by_cases b : z = y
    · simp [b]
    simp only [mem_insert,a,b,false_or]
    exact ⟨fun h => by simpa [flip,a,b] using back z h,
      fun h => by simpa [flip,a,b] using lift z h⟩
  have any : (x ∈ A ∨ y ∈ A) ↔ (x ∈ B ∨ y ∈ B) := by
    constructor
    · rintro (h|h)
      · simpa [flip] using back x h
      simpa [flip,neq.symm,or_comm] using back y h
    rintro (h|h)
    · simpa [flip] using lift x h
    simpa [flip,neq.symm,or_comm] using lift y h
  have eq := congrArg card same
  change ((S.card : ℤ) - B.card) + (if x ∈ B ∧ y ∈ B then 1 else 0) =
    ((S.card : ℤ) - A.card) + (if x ∈ A ∧ y ∈ A then 1 else 0)
  by_cases ax : x ∈ A <;> by_cases ay : y ∈ A <;> by_cases bx : x ∈ B <;>
    by_cases yy : y ∈ B <;> simp [ax,ay,bx,yy,neq,card_insert_of_notMem] at any eq ⊢ <;> omega

structure Setting (L : I → Finset V) (U M Q : Finset I) (x y : V) : Prop where
  least : Block L U M
  top : Peak L U Q
  big : ∀ A, Peak L U A → A ⊆ Q
  out : y ∉ Q.biUnion L
  diff : x ≠ y

variable (h : Setting L U M Q x y) (p : I → Bool)
include h

theorem bound (s : S ⊆ U) :
    val L S + bonus L x y S ≤ val L M ∧
    (val L S + bonus L x y S = val L M → M ⊆ S) := by
  unfold bonus
  split
  · next a =>
      have lt : val L S < val L M := by
        apply lt_of_not_ge
        intro ge
        have sub := h.big S ⟨s,fun _ t => (h.least.1.2 _ t).trans ge⟩
        exact h.out (biUnion_subset_biUnion_of_subset_left L sub a.2)
      refine ⟨by omega, fun he i hi => ?_⟩
      by_contra miss
      have := outside L h.least h.top h.big hi h.out s miss a.2
      omega
  · simp only [add_zero]
    exact ⟨h.least.1.2 _ s, fun he => h.least.2 S
      ⟨s,fun T t => (h.least.1.2 T t).trans he.ge⟩⟩

theorem exactPeak (s : S ⊆ U) :
    val (change L p x y) S ≤ val L M ∧
    (val (change L p x y) S = val L M ↔
      bonus (change L p x y) x y S = 0 ∧ val L S + bonus L x y S = val L M) := by
  have a := (bound h s).1
  have b := score (L := L) h.diff p S
  have c : 0 ≤ bonus (change L p x y) x y S := by unfold bonus; split <;> omega
  omega

omit [DecidableEq I] in
theorem atBlock :
    val (change L p x y) M + bonus (change L p x y) x y M = val L M := by
  rw [score h.diff]
  have a : y ∉ M.biUnion L :=
    fun hy => h.out (biUnion_subset_biUnion_of_subset_left L (h.big _ h.least.1) hy)
  simp [bonus,a]

theorem stable (a : bonus (change L p x y) x y M = 0) :
    Block (change L p x y) U M ∧ val (change L p x y) M = val L M := by
  have eq := atBlock h p
  rw [a,add_zero] at eq
  refine ⟨⟨⟨h.least.1.1,fun _ t => (exactPeak h p t).1.trans eq.ge⟩,?_⟩,eq⟩
  intro T t
  have w := (exactPeak h p t.1).2.mp
    (le_antisymm (exactPeak h p t.1).1 (eq ▸ t.2 M h.least.1.1))
  exact (bound h t.1).2 w.2

theorem descent (a : bonus (change L p x y) x y M = 1) :
    Peak (change L p x y) U M ∧ val (change L p x y) M = val L M - 1 := by
  have eq := atBlock h p
  rw [a] at eq
  refine ⟨⟨h.least.1.1,fun S s => ?_⟩,by omega⟩
  have e := exactPeak h p s
  by_contra bad
  have t := e.2.mp (by omega)
  have sub := biUnion_subset_biUnion_of_subset_left (change L p x y) ((bound h s).2 t.2)
  have zero := t.1
  unfold bonus at a zero
  split at a
  · next both => rw [if_pos ⟨sub both.1,sub both.2⟩] at zero; omega
  omega

theorem reversible (a : bonus (change L p x y) x y M = 0)
    (r : Peak (change L p x y) U S) (keep : x ∈ M.biUnion (change L p x y)) :
    y ∉ S.biUnion (change L p x y) := by
  obtain ⟨b,eq⟩ := stable h p a
  have eq' := le_antisymm (exactPeak h p r.1).1 ((eq.symm.le).trans (r.2 _ b.1.1))
  have zero := ((exactPeak h p r.1).2.mp eq').1
  intro hy
  have hx := biUnion_subset_biUnion_of_subset_left _ (b.2 S r) keep
  simp [bonus,hx,hy] at zero

omit [DecidableEq I] in
theorem support (z : Bool) (v : V) (hv : v = if z then y else x) :
    v ∈ M.biUnion (change L p x y) ↔ ∃ i ∈ M, x ∈ L i ∧ p i = z := by
  have no (i : I) (hi : i ∈ M) : y ∉ L i := fun w =>
    h.out (mem_biUnion.mpr ⟨_,h.big _ h.least.1 hi,w⟩)
  rw [mem_biUnion]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  rw [membership,hv]
  cases z <;> cases ha : p i <;> simp [flip,h.diff.symm,no i hi]

theorem rigid (minimal : ∃ S ⊆ U, val L M ≤ val (change L p x y) S)
    {i j : I} (a : i ∈ M) (b : j ∈ M) (u : x ∈ L i) (v : x ∈ L j) :
    p i = p j := by
  obtain ⟨S,s,w⟩ := minimal
  have e := ((exactPeak h p s).2.mp (le_antisymm (exactPeak h p s).1 w))
  have sub := biUnion_subset_biUnion_of_subset_left (change L p x y) ((bound h s).2 e.2)
  have aux (k : I) (hk : k ∈ M) (uk : x ∈ L k) :
      (if p k then y else x) ∈ S.biUnion (change L p x y) :=
    sub ((support h p (p k) _ rfl).mpr ⟨k,hk,uk,rfl⟩)
  have left := aux i a u
  have right := aux j b v
  have zero := e.1
  cases f : p i <;> cases g : p j <;> simp_all only [Bool.false_eq_true,if_false,
    if_true,bonus, and_self,one_ne_zero]

omit h in
omit [DecidableEq I] in
theorem necessary (b : Block L U M) (q : Peak L U Q) (ne : x ≠ y)
    (drop : ∀ S ⊆ U, val (change L p x y) S < val L M) :
    (x ∈ M.biUnion L ∧ y ∉ Q.biUnion L) ∨ (y ∈ M.biUnion L ∧ x ∉ Q.biUnion L) := by
  have gain (T : Finset I) (t : Peak L U T) :
      bonus L x y T = 0 ∧ bonus (change L p x y) x y T = 1 := by
    have eqn := score (L := L) ne p T
    have := drop T t.1
    have := t.2 M b.1.1
    have lo : 0 ≤ bonus (change L p x y) x y T := by unfold bonus; split <;> omega
    have hi : bonus L x y T ≤ 1 := by unfold bonus; split <;> omega
    have lo2 : 0 ≤ bonus L x y T := by unfold bonus; split <;> omega
    have hi2 : bonus (change L p x y) x y T ≤ 1 := by unfold bonus; split <;> omega
    omega
  have seen : x ∈ M.biUnion L ∨ y ∈ M.biUnion L := by
    have one := (gain M b.1).2
    unfold bonus at one
    split at one
    · next e =>
        obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp e.1
        rw [membership] at hi'
        split at hi'
        · exact .inr (mem_biUnion.mpr ⟨_,hi,by simpa [flip] using hi'⟩)
        exact .inl (mem_biUnion.mpr ⟨_,hi,hi'⟩)
    omega
  have sub := biUnion_subset_biUnion_of_subset_left L (b.2 Q q)
  have no := (gain Q q).1
  rcases seen with a|a
  · exact .inl ⟨a,fun hy => by simp [bonus,sub a,hy] at no⟩
  exact .inr ⟨a,fun hx => by simp [bonus,sub a,hx] at no⟩

omit h in
omit [DecidableEq I] in
theorem increaseIff (b : Block L U M) (ne : x ≠ y) :
    (∃ S ⊆ U, val L M < val (change L p x y) S) ↔
    ∃ S, Peak L U S ∧ bonus L x y S = 1 ∧ bonus (change L p x y) x y S = 0 := by
  constructor
  · rintro ⟨S,s,a⟩
    have eqn := score (L := L) ne p S
    have := b.1.2 _ s
    refine ⟨S,⟨s,fun T t => ?_⟩,?_⟩
    · have := b.1.2 T t
      unfold bonus at eqn
      split at eqn <;> split at eqn <;> omega
    have lo : 0 ≤ bonus (change L p x y) x y S := by unfold bonus; split <;> omega
    have hi : bonus L x y S ≤ 1 := by unfold bonus; split <;> omega
    omega
  rintro ⟨S,s,a,c⟩
  have := score (L := L) ne p S
  have := s.2 _ b.1.1
  exact ⟨S,s.1,by omega⟩

omit h
variable {D R : Finset I}
theorem growthMany (K : I → Finset V) (dis : Disjoint S D) :
    val K (S ∪ D) = val K S + D.card - ((D.biUnion K \ S.biUnion K).card : ℤ) := by
  unfold val
  rw [union_biUnion,card_union_of_disjoint dis,union_comm (S.biUnion K)]
  have := card_sdiff_add_card_inter (D.biUnion K) (S.biUnion K)
  have := card_union_add_card_inter (D.biUnion K) (S.biUnion K)
  omega

theorem layers (K : I → Finset V) (d : ℤ) (dis : Disjoint R D) :
    (∀ X ⊆ R ∪ D, val K X < d) ↔
    ∀ S ⊆ R, d - D.card ≤ val K S → ∀ B ⊆ D,
      val K S + B.card - d + 1 ≤ ((B.biUnion K \ S.biUnion K).card : ℤ) := by
  constructor
  · intro g S s _ B a
    have := g (S ∪ B) (union_subset_union s a)
    rw [growthMany K (dis.mono s a)] at this
    omega
  intro g X sub
  have u : X ∩ R ⊆ R := inter_subset_right
  have w : X ∩ D ⊆ D := inter_subset_right
  have eq : X ∩ R ∪ X ∩ D = X := by rw [← inter_union_distrib_left,inter_eq_left.mpr sub]
  rw [← eq,growthMany K (dis.mono u w)]
  have := card_le_card w
  by_cases a : d - D.card ≤ val K (X ∩ R)
  · have := g _ u a _ w
    omega
  omega

/- Edges of a complete graph encoded by a symmetric owner function.
   Diagonal values do not matter. -/
def Legal (c : V → V → I) (x y : V) (p : I → Bool) : Prop :=
  ∀ z, z ≠ x → z ≠ y → p (c x z) = p (c y z)

def repaint (c : V → V → I) (p : I → Bool) (x y u v : V) :=
  if p (c u v) then c (flip x y u) (flip x y v) else c u v

omit [DecidableEq I] in
theorem sideEq {c : V → V → I} (sym : ∀ u v, c u v = c v u)
    (diff : x ≠ y) (legal : Legal c x y p) {u v : V} (ne : u ≠ v) :
    p (c (flip x y u) (flip x y v)) = p (c u v) := by
  by_cases a : u = x
  · subst u
    by_cases b : v = y
    · subst v
      simpa [flip,diff.symm] using congrArg p (sym y x)
    simpa [flip,ne.symm,b] using (legal v ne.symm b).symm
  by_cases b : u = y
  · subst u
    by_cases t : v = x
    · subst v
      simpa [flip,diff.symm] using congrArg p (sym x y)
    simpa [flip,diff.symm,t,ne.symm] using legal v t ne.symm
  by_cases e : v = x
  · subst v
    simp only [flip,a,b,if_false,if_true]
    rw [sym u y,sym u x]
    exact (legal u a b).symm
  by_cases f : v = y
  · subst v
    simp only [flip,a,b,diff.symm,if_false,if_true]
    rw [sym u y,sym u x]
    exact legal u a b
  simp [flip,a,b,e,f]

omit [DecidableEq I] in
theorem partition {c : V → V → I} (sym : ∀ u v, c u v = c v u)
    (diff : x ≠ y) (legal : Legal c x y p) {u v : V} (ne : u ≠ v) (i : I) :
    repaint c p x y u v = i ↔
    c (if p i then flip x y u else u) (if p i then flip x y v else v) = i := by
  have eq := sideEq p sym diff legal ne
  unfold repaint
  by_cases s : p (c u v) = p i
  · rw [s]
    cases p i <;> simp
  have a : c u v ≠ i := fun e => s (congrArg p e)
  have b : c (flip x y u) (flip x y v) ≠ i := fun e => s (eq.symm.trans (congrArg p e))
  cases p (c u v) <;> cases p i <;> simp [a,b]

def Linked (c : V → V → I) (x y : V) (i j : I) : Prop :=
  ∀ r : I → Prop, r i → (∀ z, z ≠ x → z ≠ y → (r (c x z) ↔ r (c y z))) → r j

theorem connectedSupport {c : V → V → I} (h : Setting L U M Q x y)
    (minimal : ∀ a, Legal c x y a → ∃ S ⊆ U, val L M ≤ val (change L a x y) S)
    {i j : I} (a : i ∈ M) (b : j ∈ M) (u : x ∈ L i) (v : x ∈ L j) :
    Linked c x y i j := by
  classical
  intro r ri cl
  let t := fun k => decide (r k)
  have l : Legal c x y t := by
    intro z ax ay
    simp [t,cl z ax ay]
  have w := rigid h t (minimal t l) a b u v
  simpa [t,ri] using w
end E743.Cut

namespace E743.Trap
/- K6. Tree edges in order:
   45 / 03 34 / 12 15 23 / 04 05 14 25 / 01 02 13 24 35.
   The matrix uses row numbers 0..4. Each of the 32 cuts encodes its
   Boolean side function by successive binary digits. We only have to
   compare the sides of colours which actually change an edge. -/
def row (u v : Nat) : Nat :=
  ([[5,4,4,1,3,3],[4,5,2,4,3,2],[4,2,5,2,4,3],
    [1,4,2,5,1,4],[3,3,4,1,5,0],[3,2,3,4,0,5]][u]?.getD [])[v]?.getD 5

def checkCut (x y mask : Nat) : Bool :=
  let side := fun i => mask.testBit i
  let pairs := ((List.range 6).filter (fun z => z != x && z != y)).map
    (fun z => (row x z, row y z))
  !(pairs.all (fun a => side a.1 == side a.2)) ||
    [true,false].any (fun b => pairs.all (fun a => a.1 == a.2 || side a.1 == b))

set_option maxHeartbeats 4000000 in
theorem frozen : ((List.range 6).all fun x => (List.range x).all fun y =>
    (List.range 32).all (checkCut x y)) = true := by decide +kernel
end E743.Trap
