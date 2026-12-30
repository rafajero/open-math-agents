/- Erdős 580, OH21. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Statement by @timlantin, diameter split by @PhantasticUniverse.
Double pruning for link rows with their own forests. Uses STR37.1 as
verified in OH20. Adapts the anchor-first order of XSOI02.4.
Auxiliary results only. The estimate after prepayment credits rev18. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith

namespace E580.OH21
open Finset

/- The following two private proofs are from BranchTransfer.lean,
OH20 commit a4a1b48f8aab8e35e068c20b7f35d93879c7cf4e, by the same authors.
Included here so this file checks with Mathlib alone. -/
/-- Quantitative two-sided pruning (STR37.1).
The deficit of a column below threshold t pays for deleted rows. -/
private theorem survivingRows {X Y : Type*} [DecidableEq X]
    (s : Finset X) (v : Finset Y) (E : X → Y → Prop) [∀ x, DecidablePred (E x)]
    (p t D : ℕ) (degree : ∀ x ∈ s, D ≤ (v.filter (E x)).card) :
    ∃ a ⊆ s, ∃ b ⊆ v,
      (∀ x ∈ a, p < (b.filter (E x)).card) ∧
      (∀ y ∈ b, t < (a.filter fun x => E x y).card) ∧
      (s.card - a.card)*(D-p) ≤ v.card*t := by
  let n := fun (a : Finset X) (y : Y) => (a.filter fun x => E x y).card
  let pot := fun a => ∑ y ∈ v, (t - n a y)
  suffices step : ∀ a ⊆ s, (s.card - a.card)*(D-p) ≤ pot a →
      ∃ a' ⊆ s, ∃ b ⊆ v, (∀ x ∈ a', p < (b.filter (E x)).card) ∧
        (∀ y ∈ b, t < n a' y) ∧ (s.card - a'.card)*(D-p) ≤ v.card*t by
    exact step s Subset.rfl (by simp)
  intro a
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    intro sub inv
    let b := v.filter fun y => t < n a y
    by_cases ok : ∀ x ∈ a, p < (b.filter (E x)).card
    · refine ⟨a, sub, b, filter_subset _ _, ok, fun y hy => (mem_filter.mp hy).2, inv.trans ?_⟩
      simpa using sum_le_sum (s := v) (f := fun y => t - n a y)
        (g := fun _ => t) (fun _ _ => Nat.sub_le ..)
    push Not at ok
    obtain ⟨x,hx,hsmall⟩ := ok
    let bad := fun y => E x y ∧ ¬t < n a y
    have cost : D-p ≤ (v.filter bad).card := by
      have part := card_filter_add_card_filter_not (s := v.filter (E x)) (fun y => t < n a y)
      have swap : (b.filter (E x)) = (v.filter (E x)).filter (fun y => t < n a y) := by
        ext y
        simp [b, and_assoc, and_comm]
      rw [swap] at hsmall
      rw [filter_filter, filter_filter] at part
      rw [filter_filter] at hsmall
      have low := degree x (sub hx)
      unfold bad
      omega
    have growth : pot a + (v.filter bad).card ≤ pot (a.erase x) := by
      unfold pot
      rw [card_filter, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have mono : n (a.erase x) y ≤ n a y :=
        card_le_card (filter_subset_filter _ (erase_subset ..))
      split
      next h =>
        have eq : n (a.erase x) y = n a y - 1 := by
          unfold n
          rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hx, h.1⟩)]
        have one : 0 < n a y := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h.1⟩⟩
        have := h.2
        omega
      next => omega
    apply ih (a.erase x) (erase_ssubset hx) ((erase_subset ..).trans sub)
    have eq : s.card - (a.erase x).card = s.card - a.card + 1 := by
      rw [card_erase_of_mem hx]
      have := card_le_card sub
      have := card_pos.mpr (show a.Nonempty from ⟨x,hx⟩)
      omega
    rw [eq, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add inv cost).trans growth

/-- Rebuild a forest in parent order. Fixed positions are excluded by A.
Only earlier roles whose domains meet A i are charged against its menu.
Unlike an exchange that allows old positions to stay, this construction
requires fresh space and needs no compatibility with old images. -/
private theorem replant {I V : Type*} [LinearOrder I] [DecidableEq V] [Nonempty V]
    (s : Finset I) (A : I → Finset V) (C : I → V → I → V → Prop)
    (room : ∀ i ∈ s, ∀ f : I → V, (∀ j ∈ s, j < i → f j ∈ A j) →
      ∃ L ⊆ A i, (s.filter fun j => j < i ∧ ¬Disjoint (A j) (A i)).card < L.card ∧
        ∀ x ∈ L, ∀ j ∈ s, j < i → C j (f j) i x) :
    ∃ f : I → V, Set.InjOn f s ∧ (∀ i ∈ s, f i ∈ A i) ∧
      ∀ i ∈ s, ∀ j ∈ s, j < i → C j (f j) i (f i) := by
  suffices step : ∀ S ⊆ s, (∀ i ∈ S, ∀ j ∈ s, j < i → j ∈ S) →
      ∃ f : I → V, Set.InjOn f S ∧ (∀ i ∈ S, f i ∈ A i) ∧
        ∀ i ∈ S, ∀ j ∈ S, j < i → C j (f j) i (f i) from
    step s Subset.rfl (fun _ _ _ hj _ => hj)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sub down
    by_cases hn : S.Nonempty
    · let i := S.max' hn
      have hi : i ∈ S := max'_mem S hn
      let T := S.erase i
      have lt : ∀ j ∈ T, j < i := fun j hj =>
        lt_of_le_of_ne (S.le_max' j (mem_erase.mp hj).2) (mem_erase.mp hj).1
      have prev : ∀ j ∈ s, j < i → j ∈ T := fun j hj l =>
        mem_erase.mpr ⟨l.ne,down i hi j hj l⟩
      obtain ⟨f, inj, mem, pairs⟩ := ih T (erase_ssubset hi) ((erase_subset i S).trans sub)
        (fun x hx j hj l => prev j hj (lt_trans l (lt x hx)))
      obtain ⟨L, inc, size, compat⟩ := room i (sub hi) f (fun j hj l => mem j (prev j hj l))
      obtain ⟨x,hx,fresh⟩ := exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt (card_image_le (f := f)) size)
      let p := Function.update f i x
      have pi : p i = x := Function.update_self _ _ _
      have pt : ∀ j ∈ T, p j = f j := fun j hj => Function.update_of_ne (lt j hj).ne _ _
      have apart : ∀ j ∈ T, p j ≠ p i := by
        intro j hj eq
        rw [pt j hj,pi] at eq
        apply fresh
        refine mem_image.mpr ⟨j,mem_filter.mpr ⟨sub (mem_erase.mp hj).2,lt j hj,?_⟩,eq⟩
        exact fun dis => disjoint_left.mp dis (mem j hj) (eq.symm ▸ inc hx)
      have casesS : ∀ j ∈ S, j = i ∨ j ∈ T :=
        fun _ hj => or_iff_not_imp_left.mpr fun ne => mem_erase.mpr ⟨ne,hj⟩
      refine ⟨p, ?_, ?_, ?_⟩
      · intro j hj k hk eq
        rcases casesS j hj with rfl | tj <;> rcases casesS k hk with rfl | tk
        · rfl
        · exact (apart k tk eq.symm).elim
        · exact (apart j tj eq).elim
        · rw [pt j tj, pt k tk] at eq
          exact inj tj tk eq
      · intro j hj
        rcases casesS j hj with rfl | tj
        · rw [pi]
          exact inc hx
        · rw [pt j tj]
          exact mem j tj
      · intro k hk j hj l
        have tj := prev j (sub hj) (lt_of_lt_of_le l (S.le_max' k hk))
        rw [pt j tj]
        rcases casesS k hk with rfl | tk
        · rw [pi]
          exact compat x hx j (sub hj) l
        · rw [pt k tk]
          exact pairs k tk j tj l
    · obtain ⟨v⟩ := ‹Nonempty V›
      refine ⟨fun _ => v, ?_, ?_, ?_⟩ <;> simp [not_nonempty_iff_eq_empty.mp hn]



/-- Either few centers remain or two cores coexist. Each link in the
second core is a surviving row of the first, even if the sets of physical
vertices overlap. E points from a row to a forest column, F from a
center to a link. -/
theorem jointCores {V : Type*} [DecidableEq V]
    (X Y R : Finset V) (E F : V → V → Prop) [DecidableRel E] [DecidableRel F]
    (K a r t D lossCap : ℕ) (hpos : 0 < r) (ha : 0 < a) (scale : 128*r ≤ a)
    (size : X.card ≤ K) (volume : 4*K ≤ 9*a + 4*R.card)
    (floorD : ∀ x ∈ X, D ≤ (Y.filter (E x)).card)
    (pay : Y.card*t ≤ (lossCap)*(D-t)) (gap : t < D)
    (contacts : ∀ z ∈ R, 11*a + 16*lossCap ≤ 16*(X.filter (F z)).card) :
    R.card ≤ 8*r ∨
    ∃ A ⊆ X, ∃ B ⊆ Y, ∃ C ⊆ R, ∃ P ⊆ A, C.Nonempty ∧
      (∀ x ∈ A, t < (B.filter (E x)).card) ∧
      (∀ y ∈ B, t < (A.filter fun x => E x y).card) ∧
      (∀ z ∈ C, 2*r < (P.filter (F z)).card) ∧
      (∀ x ∈ P, 2*r < (C.filter fun z => F z x).card) := by
  by_cases small : R.card ≤ 8*r
  · exact Or.inl small
  obtain ⟨A,ax,B,by',da,db,cost⟩ := survivingRows X Y E t t D floorD
  have loss := Nat.le_of_mul_le_mul_right (cost.trans pay) (show 0 < D-t by omega)
  have enough : ∀ z ∈ R, 11*a/16 ≤ (A.filter (F z)).card := by
    intro z hz
    have sub : X.filter (F z) ⊆ A.filter (F z) ∪ (X \ A) := by
      intro x hx
      by_cases hx' : x ∈ A
      · exact mem_union_left _ (mem_filter.mpr ⟨hx',(mem_filter.mp hx).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,hx'⟩)
    have b := (card_le_card sub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset ax] at b
    have := contacts z hz
    omega
  obtain ⟨C,cr,P,pa,dc,dp,cover⟩ :=
    survivingRows R A F (2*r) (2*r) (11*a/16) enough
  refine Or.inr ⟨A,ax,B,by',C,cr,P,pa,?_,da,db,dc,dp⟩
  by_contra! empty
  rw [empty,card_empty,Nat.sub_zero] at cover
  have upper := cover.trans (Nat.mul_le_mul_right (2*r) ((card_le_card ax).trans size))
  have big : 8*r < R.card := by omega
  have low : 10*a + 32*r ≤ 16*(11*a/16-2*r) := by omega
  nlinarith [Nat.mul_le_mul_left R.card low, Nat.mul_le_mul_left (8*r) volume,
    Nat.mul_lt_mul_of_pos_left big ha]

/-- Prescribed independent anchors are installed before the rest of a
forest. The domains of rows and columns may overlap physically. External
fixed vertices can also be included among the anchors. -/
theorem anchoredForest {I V : Type*} [LinearOrder I] [DecidableEq V] [Nonempty V]
    (s roots : Finset I) (D : I → Finset V) (p : I → I) (f : I → V)
    (E : V → V → Prop) [DecidableRel E]
    (inj : Set.InjOn f roots) (fixed : ∀ i ∈ roots, f i ∈ D i)
    (first : ∀ i ∈ roots, ∀ j ∈ s, j < i → j ∈ roots)
    (parent : ∀ i ∈ s, i ∉ roots → p i ∈ s ∧ p i < i)
    (floorD : ∀ i ∈ s, i ∉ roots → ∀ x ∈ D (p i),
      s.card ≤ ((D i).filter (E x)).card) :
    ∃ g : I → V, Set.InjOn g s ∧ (∀ i ∈ s, g i ∈ D i) ∧
      (∀ i ∈ s, i ∈ roots → g i = f i) ∧
      ∀ i ∈ s, i ∉ roots → E (g (p i)) (g i) := by
  let A := fun i => if i ∈ roots then {f i} else D i
  let C := fun j x i y => i ∉ roots → j = p i → E x y
  have sub : ∀ i, A i ⊆ D i := by
    intro i
    unfold A
    split
    next hi => exact singleton_subset_iff.mpr (fixed i hi)
    next => exact Subset.rfl
  have room : ∀ i ∈ s, ∀ g : I → V, (∀ j ∈ s, j < i → g j ∈ A j) →
      ∃ L ⊆ A i, (s.filter fun j => j < i ∧ ¬Disjoint (A j) (A i)).card < L.card ∧
        ∀ x ∈ L, ∀ j ∈ s, j < i → C j (g j) i x := by
    intro i hi g prev
    by_cases h : i ∈ roots
    · refine ⟨A i, Subset.rfl, ?_, fun _ _ _ _ _ hn => (hn h).elim⟩
      have emp : (s.filter fun j => j < i ∧ ¬Disjoint (A j) (A i)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        obtain ⟨js,lt,nd⟩ := mem_filter.mp hj
        have jr := first i h j js lt
        exact nd (by simp [A,jr,h,show f j ≠ f i from fun e => lt.ne (inj jr h e)])
      rw [emp]
      simp [A,h]
    · obtain ⟨hs,lt⟩ := parent i hi h
      refine ⟨(D i).filter (E (g (p i))), by simp [A,h], ?_, ?_⟩
      · refine lt_of_lt_of_le ?_ (floorD i hi h _ (sub _ (prev _ hs lt)))
        apply card_lt_card
        refine ⟨filter_subset _ _,fun bad => ?_⟩
        exact (lt_irrefl i) (mem_filter.mp (bad hi)).2.1
      · intro y hy j _ _ _ eq
        rw [eq]
        exact (mem_filter.mp hy).2
  obtain ⟨g,ig,mg,eg⟩ := replant s A C room
  refine ⟨g,ig,fun i hi => sub i (mg i hi),?_,?_⟩
  · intro i hi h
    simpa [A,h] using mg i hi
  · intro i hi hn
    exact eg i hi _ (parent i hi hn).1 (parent i hi hn).2 hn rfl

/-- The future centers have an above-average sum of column demands.
C columns have already been used by the link forests. -/
theorem lateReserve (a M C q J r s w : ℕ) (pos : 0 < r)
    (count : s ≤ r) (mass : q+C+M ≤ a) (avg : s*q ≤ r*J)
    (margin : r*w+C+M ≤ a) : M+s*w+q+C ≤ a+J := by
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith [Nat.mul_le_mul_left (r-s) mass,
    Nat.mul_le_mul_left s margin,
    congrArg (fun v => v*(q+C+M)) (Nat.sub_add_cancel count),
    congrArg (fun v => v*a) (Nat.sub_add_cancel count)]

/-- A larger descendant subtree only affects the pruning at the lock. -/
theorem exteriorLoss (K a B T D n : ℕ) (ha : 0 < a) (hk : 2*a ≤ K)
    (hb : 2 ≤ B) (space : 8*B*T ≤ a)
    (deg : 64*B*D + 128*B*a ≥ 64*B*K + 63*a)
    (cost : n*(D-T) ≤ K*T) : n ≤ 3*B*T := by
  have h : K ≤ 3*B*(D-T) := by
    have left := Nat.mul_le_mul_left B (show D ≤ (D-T)+T by omega)
    nlinarith [Nat.mul_le_mul_right (K-2*a) hb,
      congrArg (fun x => B*x) (Nat.sub_add_cancel hk), Nat.sub_add_cancel hk]
  have pos : 0 < D-T := by
    by_contra! bad
    rw [show D-T = 0 by omega, Nat.mul_zero] at h
    omega
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith [Nat.mul_le_mul_right T h]

/-- Joint numerical hypotheses for the full and low-only host passes. -/
theorem twoBudgets (a K d S r : ℕ) (ha : 0 < a) (hk : 2*a ≤ K)
    (lim : 16*S ≤ a) (slack : 128*d ≤ a) (width : 16*r ≤ d) :
    let t := 2*(S+r)
    let D := K-a-d-S
    t < D ∧ 2*K*t ≤ 5*(S+r)*(K-t) ∧ K*t ≤ 5*(S+r)*(D-t) ∧
      11*a+16*(5*(S+r)+8*r) ≤ 16*(a+d) ∧ 8*(a+d+S) ≤ 9*a := by
  dsimp
  refine ⟨by omega,?_,?_,by omega,by omega⟩
  · nlinarith [Nat.mul_le_mul_left (S+r) (show 4*K ≤ 5*(K-2*(S+r)) by omega)]
  · nlinarith [Nat.mul_le_mul_left (S+r) (show 2*K ≤ 5*(K-a-d-S-2*(S+r)) by omega)]

end E580.OH21
