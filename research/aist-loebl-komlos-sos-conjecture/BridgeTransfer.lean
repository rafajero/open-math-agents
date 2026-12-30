/- Erdős 580, OH17. Rafael Jerônimo de Lima e Silva with Codex. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace E580.OH17
open Finset
variable {V I : Type*}

/-- Incidence surplus produces a single bridge seeing both sides. -/
theorem mixedBridge (s : Finset V) (a b : V → ℕ) (p q : ℕ)
    (ha : ∀ x ∈ s, a x ≤ p) (hb : ∀ x ∈ s, b x ≤ q)
    (surplus : s.card * (p * q) < (∑ x ∈ s, a x) * q + (∑ x ∈ s, b x) * p) :
    ∃ x ∈ s, 0 < a x ∧ 0 < b x ∧ (p < 2 * a x ∨ q < 2 * b x) := by
  by_contra! h
  apply Nat.not_le_of_gt surplus
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  calc
    _ ≤ ∑ _x ∈ s, p * q := by
      refine sum_le_sum fun x hx => ?_
      by_cases l : a x = 0
      · simpa [l, Nat.mul_comm] using Nat.mul_le_mul_right p (hb x hx)
      by_cases r : b x = 0
      · simpa [r] using Nat.mul_le_mul_right q (ha x hx)
      obtain ⟨u,v⟩ := h x hx (by omega) (by omega)
      have f := Nat.mul_le_mul_right q u
      have g := Nat.mul_le_mul_right p v
      rw [Nat.mul_assoc] at f g
      rw [Nat.mul_comm q p] at g
      omega
    _ = _ := by simp

/-- Simultaneously delay independent subsets of the two colours. -/
theorem pairedDelay [DecidableEq V] (s : Finset I) (t : Finset V)
    (N : I → Finset V) (k d : ℕ) (hs : k ≤ s.card) (ht : k + k * d ≤ t.card)
    (deg : ∀ i ∈ s, (N i).card ≤ d) :
    ∃ u ⊆ s, ∃ v ⊆ t, u.card = k ∧ v.card = k ∧ ∀ i ∈ u, Disjoint (N i) v := by
  obtain ⟨u,hu,cu⟩ := le_card_iff_exists_subset_card.mp hs
  have block : (u.biUnion N).card ≤ k * d := by
    calc
      _ ≤ ∑ i ∈ u, (N i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ u, d := sum_le_sum fun i hi => deg i (hu hi)
      _ = _ := by simp [cu]
  have space := card_le_card_sdiff_add_card (s := t) (t := u.biUnion N)
  obtain ⟨v,hv,cv⟩ := le_card_iff_exists_subset_card.mp
    (show k ≤ (t \ u.biUnion N).card by omega)
  refine ⟨u,hu,v,hv.trans sdiff_subset,cu,cv,fun i hi => disjoint_left.mpr ?_⟩
  exact fun _ h1 h2 => (mem_sdiff.mp (hv h2)).2 (mem_biUnion.mpr ⟨i,hi,h1⟩)

/-- Distinct representatives after local and common losses. -/
theorem restoreDelay [DecidableEq V] [Fintype I] (pool used : Finset V)
    (bad : I → Finset V) (d : ℕ)
    (loss : ∀ i, (bad i).card ≤ d)
    (room : Fintype.card I + used.card + d ≤ pool.card) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ pool \ (used ∪ bad i) := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i => pool \ (used ∪ bad i))).mp
  intro s
  rcases s.eq_empty_or_nonempty with e | ⟨i,hi⟩
  · simp [e]
  have a := card_le_card_sdiff_add_card (s := pool) (t := used ∪ bad i)
  have b := card_union_le used (bad i)
  have c := loss i
  have e := card_le_univ s
  exact le_trans (show s.card ≤ (pool \ (used ∪ bad i)).card by omega)
    (card_le_card (subset_biUnion_of_mem (fun j => pool \ (used ∪ bad j)) hi))

/-- Cost of forcing all roots into a vertex cover. -/
theorem forcedForest (s : Finset I) (cost mass : I → ℕ)
    (h : ∀ i ∈ s, 0 < mass i ∧ 2 * cost i ≤ mass i + 1) :
    3 * (∑ i ∈ s, cost i) ≤ 2 * (∑ i ∈ s, mass i) +
      ∑ i ∈ s, if mass i = 1 then 1 else 0 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨a,b⟩ := h i hi
  split <;> omega

/-- The last positions can be filled even without any unused margin. -/
theorem finishSquare [DecidableEq I] [DecidableEq V] [Fintype I]
    (pool : Finset V) (L : I → Finset V) (d : ℕ)
    (size : Fintype.card I ≤ pool.card)
    (rows : ∀ i, d ≤ (L i).card)
    (cols : ∀ x ∈ pool, (univ.filter fun i => x ∉ L i).card ≤ d) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro s
  rcases s.eq_empty_or_nonempty with e | ⟨i,hi⟩
  · simp [e]
  by_cases h : s.card ≤ d
  · exact (h.trans (rows i)).trans (card_le_card (subset_biUnion_of_mem L hi))
  refine (card_le_univ s).trans (size.trans (card_le_card ?_))
  intro x hx
  by_contra bad
  apply h
  refine le_trans (card_le_card ?_) (cols x hx)
  exact fun j hj => mem_filter.mpr ⟨mem_univ _, fun h' => bad (mem_biUnion.mpr ⟨j,hj,h'⟩)⟩

/-- A fresh external column with two distinct free endpoints. -/
theorem nextSeed [DecidableEq V] (s : Finset I) (t : Finset V)
    (L : I → Finset V) (inside : ∀ i ∈ s, L i ⊆ t)
    (degree : ∀ i ∈ s, 3 ≤ (L i).card) (room : t.card < s.card * 3) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ x ∈ L i, x ∈ L j := by
  by_contra! h
  have hd : Set.PairwiseDisjoint (↑s : Set I) L := by
    intro i hi j hj ne
    exact disjoint_left.mpr (h i hi j hj ne)
  apply Nat.not_le_of_gt room
  calc
    _ = ∑ _i ∈ s, 3 := by simp
    _ ≤ ∑ i ∈ s, (L i).card := sum_le_sum degree
    _ = (s.biUnion L).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr inside)

end E580.OH17
