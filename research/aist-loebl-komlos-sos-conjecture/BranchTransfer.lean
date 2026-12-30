/- Erdős 580, OH20. Rafael Jerônimo de Lima e Silva with Codex.
Statement by @timlantin, diameter split by @PhantasticUniverse.
Uses the pruning idea of STR37.1 and a fresh-domain variant of the
ordered compatibility check in XSOI01.1. No old assignment is retained.
Counting and selection for moving entire rooted subtrees. The denominator
u - 2*g in the weighted bound was suggested by rev18. These lemmas do
not assert the full tree embedding or the official hypothesis. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith

namespace E580.OH20
open Finset

/-- Stop once the total number of immediate children exceeds g. -/
theorem crossThreshold {I : Type*} [DecidableEq I] (s : Finset I) (w : I → ℕ) (g : ℕ)
    (size : ∀ i ∈ s, 1 ≤ w i ∧ w i ≤ g) (many : g < ∑ i ∈ s, w i) :
    ∃ t ⊆ s, t.card ≤ g + 1 ∧ g < ∑ i ∈ t, w i ∧ (∑ i ∈ t, w i) ≤ 2*g := by
  let F := s.powerset.filter fun t => g < ∑ i ∈ t, w i
  have ne : F.Nonempty := ⟨s, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, many⟩⟩
  obtain ⟨t, ht, best⟩ := F.exists_min_image card ne
  obtain ⟨sub, big⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp sub
  have tn : t.Nonempty := by
    by_contra! empty
    simp [empty] at big
  obtain ⟨x,hx⟩ := tn
  have er := (erase_subset x t).trans hs
  have stop : (∑ i ∈ t.erase x, w i) ≤ g := by
    by_contra! more
    have bad := best _ (mem_filter.mpr ⟨mem_powerset.mpr er, more⟩)
    exact (not_lt.mpr bad) (card_lt_card (erase_ssubset hx))
  have count : (t.erase x).card ≤ ∑ i ∈ t.erase x, w i := by
    simpa using sum_le_sum (s := t.erase x) (f := fun _ => 1) (g := w)
      (fun i hi => (size i (er hi)).1)
  have last := (size x (hs hx)).2
  have := t.sum_erase_add w hx
  rw [card_erase_of_mem hx] at count
  exact ⟨t, hs, by omega, big, by omega⟩

/-- Charge one light column to external noncontacts.
A counts available internal rows, t counts viable external rows. -/
theorem columnCharge (k h g u A t : ℕ)
    (room : k+h ≤ u-2*g) (cap : A ≤ k+h) (ext : t ≤ u)
    (thin : 2*g < t → A+t < k) :
    (u-2*g)*(A + (if A < k-g then h+g+1 else 0)) ≤ (k+h)*(u-t) := by
  by_cases q : t ≤ 2*g
  · have small : A + (if A < k-g then h+g+1 else 0) ≤ k+h := by
      split <;> omega
    exact (Nat.mul_le_mul (show u-2*g ≤ u-t by omega) small).trans_eq (Nat.mul_comm ..)
  · have slim := thin (by omega)
    have bad : A < k-g := by omega
    rw [if_pos bad]
    have less : A+(h+g+1) + (t-2*g) ≤ k+h := by omega
    have eq : u-2*g = u-t + (t-2*g) := by omega
    nlinarith [Nat.mul_le_mul_left (u-2*g) less, Nat.mul_le_mul_right (t-2*g) room,
      congrArg (fun n => (k+h)*n) eq]

/-- Bound the number of columns that cannot supply k-g internal rows.
D is the row degree floor after exceptional columns have been discarded. -/
theorem scarceColumns {V : Type*} (s : Finset V) (A t : V → ℕ)
    (k h g u D T r : ℕ) (pos : 0 < k) (room : k+h ≤ u-2*g)
    (cap : ∀ z ∈ s, A z ≤ k+h) (ext : ∀ z ∈ s, t z ≤ u)
    (thin : ∀ z ∈ s, 2*g < t z → A z + t z < k)
    (hits : (k+h)*D ≤ ∑ z ∈ s, A z)
    (miss : (∑ z ∈ s, (u-t z)) ≤ u*T)
    (gap : T ≤ D + 5*h + r + g) (budget : T ≤ 2*(u-2*g)) :
    (s.filter fun z => A z < k-g).card ≤ 5*(k+h)+r*k := by
  let M := u-2*g
  have big : 0 < M := by omega
  have eq : u = M+2*g := by omega
  have ub : u*T ≤ M*(D + 5*h + r + 5*g) := by
    rw [eq]
    nlinarith [Nat.mul_le_mul_left M gap, Nat.mul_le_mul_left (2*g) budget]
  let b := s.filter fun z => A z < k-g
  have total : M*((∑ z ∈ s, A z) + b.card*(h+g+1)) ≤ (k+h)*(u*T) := by
    have e : b.card*(h+g+1) = ∑ z ∈ s, if A z < k-g then h+g+1 else 0 := by
      rw [← sum_filter]
      exact (sum_const_nat (m := h+g+1) (s := b) (fun _ _ => rfl)).symm
    rw [e, ← sum_add_distrib, mul_sum]
    refine le_trans ?_ (Nat.mul_le_mul_left (k+h) miss)
    rw [mul_sum]
    exact sum_le_sum fun z hz => columnCharge k h g u (A z) (t z) room
      (cap z hz) (ext z hz) (thin z hz)
  have comp : (∑ z ∈ s, A z) + b.card*(h+g+1) ≤ (k+h)*(D+5*h+r+5*g) := by
    apply Nat.le_of_mul_le_mul_left _ big
    exact total.trans ((Nat.mul_le_mul_left (k+h) ub).trans_eq (Nat.mul_left_comm ..))
  change b.card ≤ _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < h+g+1 by omega)
  nlinarith [Nat.mul_le_mul_left (r*h) pos, Nat.zero_le (r*k*g)]


/-- Quantitative two-sided pruning (STR37.1).
The deficit of a column below threshold t pays for deleted rows. -/
theorem survivingRows {X Y : Type*} [DecidableEq X]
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
theorem replant {I V : Type*} [LinearOrder I] [DecidableEq V] [Nonempty V]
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

/-- At a locked state each paid column that meets the surviving exterior
has a distinct child already outside the pivot neighborhood. -/
theorem lockedColumns {I V : Type*} [DecidableEq V] (paid : Finset I)
    (meets : I → Prop) [DecidablePred meets] (outside : Finset V)
    (child : I → V → Prop) (h : ℕ) (bound : outside.card ≤ h)
    (lock : ∀ i ∈ paid, meets i → ∃ x ∈ outside, child i x)
    (unique : ∀ i ∈ paid, ∀ j ∈ paid, ∀ x, child i x → child j x → i = j) :
    (paid.filter meets).card ≤ h := by
  let S := paid.filter meets
  have ex : ∀ i : S, ∃ x ∈ outside, child i x := fun i =>
    lock i (mem_filter.mp i.2).1 (mem_filter.mp i.2).2
  choose f hf hc using ex
  have inj : Function.Injective f := by
    intro i j eq
    exact Subtype.ext (unique i (mem_filter.mp i.2).1 j (mem_filter.mp j.2).1
      (f i) (hc i) (eq.symm ▸ hc j))
  have sub : univ.image f ⊆ outside := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hf i
  have b := (card_le_card sub).trans bound
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at b
  exact b

end E580.OH20
