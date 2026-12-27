import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-!
# Replanting high rows across a forbidden rectangle
Rafael Jerônimo de Lima e Silva with Codex. For Erdős 580, R1.H2.
Columns are specified by their sets of required images of rows already placed.
The new placement may move all previous reservations.
-/
open Finset
namespace PivotReset
variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]

omit [Fintype V] in
theorem levels (L : B → Finset V) (D C : Finset B)
    (pos : ∀ b, (L b).Nonempty)
    (rare : ∀ b ∈ D, ∀ d ∈ D, b ≠ d → D.card ≤ (L b).card ∨ D.card ≤ (L d).card)
    (mid : ∀ b ∉ D, C.card ≤ (L b).card)
    (last : ∀ b ∉ C, Fintype.card B ≤ (L b).card) :
    ∃ g : B → V, Function.Injective g ∧ ∀ b, g b ∈ L b := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro S
  have step (b : B) (hb : b ∈ S) : (L b).card ≤ (S.biUnion L).card :=
    card_le_card (subset_biUnion_of_mem L hb)
  by_cases h : S ⊆ C
  · by_cases e : S ⊆ D
    · by_cases small : S.card ≤ 1
      · by_cases n : S.Nonempty
        · obtain ⟨b,hb⟩ := n
          exact small.trans ((show 1 ≤ (L b).card from card_pos.mpr (pos b)).trans (step b hb))
        simp [not_nonempty_iff_eq_empty.mp n]
      obtain ⟨b,hb,d,hd,ne⟩ := one_lt_card.mp (by omega : 1 < S.card)
      apply (card_le_card e).trans
      exact (rare b (e hb) d (e hd) ne).elim (fun a => a.trans (step b hb)) (fun a => a.trans (step d hd))
    obtain ⟨b,hb,no⟩ := not_subset.mp e
    exact (card_le_card h).trans ((mid b no).trans (step b hb))
  obtain ⟨b,hb,no⟩ := not_subset.mp h
  exact (card_le_univ S).trans ((last b no).trans (step b hb))

omit [Fintype V] in
theorem common (U A D : Finset V) (a : A ⊆ U) (d : D ⊆ U) :
    A.card + D.card ≤ U.card + (A ∩ D).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset a d)) _

def Clean (N : V → Finset V) (S Z : Finset V) (k : ℕ) : Prop :=
  ∀ x ∈ S, k ≤ (N x).card ∧ x ∉ N x ∧ Disjoint (N x) Z ∧ (x ∈ Z → Disjoint (N x) S)

omit [Fintype V] in
theorem loss {N : V → Finset V} {S Z : Finset V} {k : ℕ}
    (h : Clean N S Z k) {x : V} (hx : x ∈ S) :
    k ≤ (N x \ S).card + ((S \ Z).card - 1) := by
  obtain ⟨deg,self,dis,iso⟩ := h x hx
  have eq := card_sdiff_add_card_inter (N x) S
  by_cases e : x ∈ Z
  · rw [disjoint_iff_inter_eq_empty.mp (iso e),card_empty] at eq
    omega
  have sub : insert x (N x ∩ S) ⊆ S \ Z := by
    apply insert_subset (mem_sdiff.mpr ⟨hx,e⟩)
    intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact mem_sdiff.mpr ⟨b,disjoint_left.mp dis a⟩
  have hi := card_le_card sub
  rw [card_insert_of_notMem (by simp [self])] at hi
  omega

theorem overlap {N : V → Finset V} {S Z : Finset V} {k : ℕ}
    (h : Clean N S Z k) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    2*k + Z.card + (S \ Z).card ≤ Fintype.card V +
      ((N x \ S) ∩ (N y \ S)).card + 2*((S \ Z).card - 1) ∧
    (x ∈ Z ∨ y ∈ Z → 2*k + Z.card + (S \ Z).card ≤ Fintype.card V +
      ((N x \ S) ∩ (N y \ S)).card + ((S \ Z).card - 1)) := by
  have sub (u : V) (hu : u ∈ S) : N u \ S ⊆ univ \ (S ∪ Z) := by
    intro w hw
    obtain ⟨a,b⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => (mem_union.mp e).elim b
      (disjoint_left.mp (h u hu).2.2.1 a)⟩
  have bound := common _ _ _ (sub x hx) (sub y hy)
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at bound
  have un := card_le_univ (S ∪ Z)
  have cs := card_union_add_card_inter S Z
  have ct := card_sdiff_add_card_inter S Z
  have lx := loss h hx
  have ly := loss h hy
  constructor
  · omega
  have zero (u : V) (hu : u ∈ S) (hz : u ∈ Z) : k ≤ (N u \ S).card := by
    rw [sdiff_eq_self_of_disjoint ((h u hu).2.2.2 hz)]
    exact (h u hu).1
  rintro (a|b)
  · have := zero x hx a
    omega
  · have := zero y hy b
    omega

/-- C is the internal set. D contains the exceptional column (if any)
and all binary columns missing the cheap rows. -/
theorem plant (N : V → Finset V) (S Z : Finset V) (k : ℕ) (h : Clean N S Z k)
    (L : B → Finset V) (D C : Finset B)
    (cost : Fintype.card B + ((S \ Z).card - 1) ≤ k)
    (thin : D.card + Fintype.card V + 2*((S \ Z).card - 1) ≤
      2*k + Z.card + (S \ Z).card)
    (wide : C.card + Fintype.card V + ((S \ Z).card - 1) ≤
      2*k + Z.card + (S \ Z).card)
    (pos : ∀ b ∈ D, (L b).Nonempty)
    (pair : ∀ b ∈ D, ∀ d ∈ D, b ≠ d → ∃ x ∈ S, ∃ y ∈ S,
      (N x \ S) ∩ (N y \ S) ⊆ L b ∨ (N x \ S) ∩ (N y \ S) ⊆ L d)
    (touch : ∀ b ∈ C, b ∉ D → ∃ x ∈ S, ∃ y ∈ S,
      (x ∈ Z ∨ y ∈ Z) ∧ (N x \ S) ∩ (N y \ S) ⊆ L b)
    (pendant : ∀ b ∉ C, ∃ x ∈ S, N x \ S ⊆ L b) :
    ∃ g : B → V, Function.Injective g ∧ ∀ b, g b ∈ L b := by
  have high (b : B) (hb : b ∉ C) : Fintype.card B ≤ (L b).card := by
    obtain ⟨x,hx,sub⟩ := pendant b hb
    have := loss h hx
    apply le_trans _ (card_le_card sub)
    omega
  have regular (b : B) (hb : b ∉ D) : C.card ≤ (L b).card := by
    by_cases e : b ∈ C
    · obtain ⟨x,hx,y,hy,cheap,sub⟩ := touch b e hb
      have := (overlap h hx hy).2 cheap
      apply le_trans _ (card_le_card sub)
      omega
    exact (card_le_univ C).trans (high b e)
  apply levels L D C _ _ regular high
  · intro b
    by_cases e : b ∈ D
    · exact pos b e
    apply card_pos.mp
    by_cases u : b ∈ C
    · exact (card_pos.mpr ⟨b,u⟩).trans_le (regular b e)
    have : Nonempty B := ⟨b⟩
    exact Fintype.card_pos.trans_le (high b u)
  intro b hb d hd ne
  obtain ⟨x,hx,y,hy,s⟩ := pair b hb d hd ne
  have := (overlap h hx hy).1
  have fit : D.card ≤ ((N x \ S) ∩ (N y \ S)).card := by omega
  exact s.imp (fun a => fit.trans (card_le_card a)) (fun a => fit.trans (card_le_card a))

theorem thresholds (a t z n k d b : ℕ)
    (defect : b ≤ 1) (size : n ≤ 2*k) (zt : t ≤ z) (ta : t ≤ a)
    (many : a + b ≤ z + 2) (few : d ≤ t+b) (large : 6 ≤ a)
    (noHard : t = a → d ≤ b) :
    d + n + 2*((a-t)-1) ≤ 2*k + z + (a-t) ∧
    (a-1-b) + n + ((a-t)-1) ≤ 2*k + z + (a-t) := by
  by_cases ht : t = a
  · have := noHard ht
    omega
  omega

/-- If u has no pivot neighbor, all common neighbors outside F must
be occupied. Counting them also tests a possible rematching. -/
theorem paid (N : V → Finset V) (F P C : Finset V) (p u : V) (k : ℕ)
    (np : p ∉ N p) (nu : u ∉ N u)
    (away : p ∉ N u) (miss : u ∉ N p) (ne : p ≠ u)
    (dis : Disjoint (N u) P) (deg : k ≤ (N p).card) (du : k ≤ (N u).card)
    (fail : ∀ v ∈ N p, v ∈ N u → v ∉ F → v ∈ C) :
    2*k+2 ≤ Fintype.card V + (F \ P).card + ((N p ∩ N u) ∩ C).card := by
  have sub : N p ∪ N u ⊆ univ \ {p,u} := by
    intro v hv
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact (mem_union.mp hv).elim np away
    · exact (mem_union.mp hv).elim miss nu
  have h := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair ne] at h
  have l := card_le_univ ({p,u} : Finset V)
  rw [card_pair ne] at l
  have s : N p ∩ N u ⊆ (F \ P) ∪ ((N p ∩ N u) ∩ C) := by
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    by_cases w : v ∈ F
    · exact mem_union_left _ (mem_sdiff.mpr ⟨w,disjoint_left.mp dis b⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hv,fail v a b w⟩)
  have lim := (card_le_card s).trans (card_union_le _ _)
  have := card_union_add_card_inter (N p) (N u)
  omega

/- Select rows to pay for all but m binary requests. Repeated requests
are allowed. The equality case on the residual matching is retained. -/
omit [Fintype V] [Fintype B] in
theorem prune (E : B → Finset V) (A : Finset V) (J : Finset B) (s m : ℕ)
    (size : s ≤ A.card) (budget : J.card ≤ m + 2*s)
    (small : A.card ≤ s + 2*m + 1) (bin : ∀ j ∈ J, (E j).card = 2) :
    ∃ Q ⊆ A, Q.card + s = A.card ∧ (J.filter fun j => E j ⊆ Q).card ≤ m := by
  classical
  induction s generalizing A J with
  | zero =>
    refine ⟨A,Subset.rfl,by omega,(card_filter_le _ _).trans ?_⟩
    omega
  | succ s ih =>
    by_cases many : ∃ x ∈ A, ∃ j ∈ J, ∃ l ∈ J, j ≠ l ∧ x ∈ E j ∧ x ∈ E l
    · obtain ⟨x,hx,j,hj,l,hl,ne,h1,h2⟩ := many
      let R := (J.erase j).erase l
      have cr : R.card + 2 = J.card := by
        have a := card_erase_add_one hj
        have b := card_erase_add_one (show l ∈ J.erase j from mem_erase.mpr ⟨ne.symm,hl⟩)
        unfold R
        omega
      have ca := card_erase_add_one hx
      obtain ⟨Q,sub,q,d⟩ := ih (A.erase x) R (by omega) (by omega) (by omega)
        (fun i h => bin i (mem_of_mem_erase (mem_of_mem_erase h)))
      refine ⟨Q,sub.trans (erase_subset _ _),by omega,le_trans (card_le_card ?_) d⟩
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      have no : x ∉ E i := fun e => (mem_erase.mp (sub (b e))).1 rfl
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => no (e.symm ▸ h2),
        mem_erase.mpr ⟨fun e => no (e.symm ▸ h1),a⟩⟩,b⟩
    obtain ⟨Q,sub,q⟩ := exists_subset_card_eq (show A.card - (s+1) ≤ A.card by omega)
    refine ⟨Q,sub,by omega,?_⟩
    let R := J.filter fun j => E j ⊆ Q
    have dis : Set.PairwiseDisjoint (R : Set B) E := by
      intro i hi j hj ne
      obtain ⟨a,b⟩ := mem_filter.mp (show i ∈ R from hi)
      obtain ⟨c,_⟩ := mem_filter.mp (show j ∈ R from hj)
      exact disjoint_left.mpr fun x u v => many ⟨x,sub (b u),i,a,j,c,ne,u,v⟩
    have bound : (R.biUnion E).card ≤ Q.card := by
      apply card_le_card
      intro x hx
      obtain ⟨i,h,w⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp h).2 w
    have eq : (∑ i ∈ R, (E i).card) = ∑ _i ∈ R, (2:ℕ) := by
      apply sum_congr rfl
      exact fun i h => bin i (mem_filter.mp h).1
    rw [card_biUnion dis, eq, sum_const, show R.card • (2:ℕ) = R.card * 2 from rfl] at bound
    change R.card ≤ m
    omega
end PivotReset
