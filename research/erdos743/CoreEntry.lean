import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Ring

/-!
# Extracting a smaller packing and scheduling two rooted extensions
Rafael Jerônimo de Lima e Silva with OpenAI Codex.
For the step of @kumagi (#371723), sibling by @Furanmai (#372263).
These are structural lemmas for the argument with consecutive stars.
The reduction of tree embeddings to the incidence data is separate.
-/

namespace CoreEntry
open Finset
variable {V I : Type*}

/-- In a column, all but one of the spokes already belong to a star.
The spanning row must meet this column, so no smaller row can use it. -/
theorem peel (outside : V) (star top lower : V → Prop)
    (full : ∀ x, x ≠ outside → star x) (used : ∃ x, top x)
    (st : ∀ x, star x → ¬ top x) (sl : ∀ x, star x → ¬ lower x)
    (tl : ∀ x, top x → ¬ lower x) :
    (∀ x, top x ↔ x = outside) ∧ (∀ x, ¬ lower x) := by
  have only : ∀ x, top x → x = outside := by
    intro x hx
    by_contra h
    exact st x (full x h) hx
  obtain ⟨x,hx⟩ := used
  have ho : top outside := only x hx ▸ hx
  refine ⟨fun y => ⟨only y,fun eq => eq.symm ▸ ho⟩,fun y => ?_⟩
  by_cases e : y = outside
  · exact tl y (e.symm ▸ ho)
  · exact sl y (full y e)

/-- All counts are undirected, doubled to avoid truncated division.
There are m+d sites away from the chosen centres. -/
theorem defect (m d low forest missing extra spill : ℕ)
    (lo : 2 * (low + missing) + 3*m = m*m + 2)
    (trees : forest + extra + 1 = m + d)
    (part : 2 * (low + forest + spill) + (m+d) = (m+d)*(m+d)) :
    2 * (missing + extra) + 2*d*m + d*d = 2*spill + 3*d := by
  have t : (m+d)*(m+d) = m*m + 2*d*m + d*d := by ring
  omega

theorem distinctCentres (m d missing extra spill : ℕ)
    (eq : 2 * (missing + extra) + 2*d*m + d*d = 2*spill + 3*d)
    (small : spill + 1 < m) : d = 0 ∧ missing + extra = spill := by
  suffices d = 0 by subst d; simp at eq; omega
  by_contra h
  have h1 := Nat.mul_le_mul_right d (show 1 ≤ d by omega)
  have h2 := Nat.mul_le_mul_left d (show spill + 2 ≤ m by omega)
  have h3 := Nat.mul_le_mul_right spill (show 1 ≤ d by omega)
  rw [Nat.mul_add] at h2
  have e : 2*d*m = 2*(d*m) := by ring
  omega

/-- Every set of at most k-1 forbidden cells in a k by k array can
be avoided. The rectangular form allows unused sites on the right. -/
theorem avoid [Fintype I] [Fintype V] [DecidableEq V] (ban : I → Finset V)
    (size : Fintype.card I ≤ Fintype.card V)
    (budget : ∑ i, (ban i).card < Fintype.card V) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∉ ban i := by
  classical
  let L := fun i => (univ : Finset V) \ ban i
  suffices ∀ S : Finset I, S.card ≤ (S.biUnion L).card by
    obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp this
    exact ⟨f,hf,fun i => (mem_sdiff.mp (hm i)).2⟩
  intro S
  by_contra! h
  have e : ∀ i ∈ S, (S.biUnion L).card + (ban i).card ≥ Fintype.card V := by
    intro i hi
    have inc : L i ⊆ S.biUnion L := fun _ he => mem_biUnion.mpr ⟨i,hi,he⟩
    have b := card_le_card inc
    have c : (L i).card + (ban i).card = Fintype.card V :=
      (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
    omega
  let b := Fintype.card V - (S.biUnion L).card
  have aux : S.card * b ≤ ∑ i ∈ S, (ban i).card := by
    simpa only [sum_const,Nat.nsmul_eq_mul] using
      sum_le_sum (s:=S) (f:=fun _ => b) (g:=fun i => (ban i).card)
        (fun i hi => Nat.sub_le_iff_le_add'.mpr (e i hi))
  have sub := sum_le_sum_of_subset (f:=fun i => (ban i).card) (subset_univ S)
  have h1 := (card_le_univ S).trans size
  have h2 : 1 ≤ b := by unfold b; omega
  have h3 : 1 ≤ S.card := by omega
  have a := Nat.mul_le_mul_right (b-1) h3
  rw [one_mul, Nat.mul_sub, Nat.mul_one] at a
  have aa := Nat.mul_le_mul_left S.card h2
  rw [Nat.mul_one] at aa
  unfold b at *
  omega

/-- Find an old site with complete subset sums and a large budget,
without spending the reserved spanning row. W counts old spokes
outside it and L counts the rows supplying those spokes. -/
theorem rich [Fintype V] (m : ℕ) (W L : V → ℕ) (hm : 3 ≤ m)
    (le : ∀ v, L v ≤ W v)
    (mass : (∑ v, W v) + 2*(m-2) = 2*∑ v, L v)
    (excess : (∑ v, (m-2 - W v)) = m-2) :
    ∃ v, W v < 2*L v ∧ 2*(m-2) ≤ 3*W v := by
  classical
  let S := univ.filter fun v => W v < 2*L v
  have a : 2*(m-2) ≤ ∑ v ∈ S, W v := by
    have e : 2 * ∑ v, L v ≤ ∑ v, (W v + (if v ∈ S then W v else 0)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro v _
      split
      · have := le v; omega
      · rename_i hv
        have b : ¬ W v < 2*L v := fun p => hv (mem_filter.mpr ⟨mem_univ _,p⟩)
        omega
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter] at e
    omega
  by_contra! h
  have l : ∀ v ∈ S, 3*W v < 2*(m-2) := fun v hv => h v (mem_filter.mp hv).2
  rcases S.eq_empty_or_nonempty with z|nz
  · simp [z] at a; omega
  have b : (∑ v ∈ S, W v) < ∑ v ∈ S, 2*(m-2-W v) := by
    refine sum_lt_sum_of_nonempty nz ?_
    intro v hv
    have := l v hv
    omega
  have c := sum_le_sum_of_subset (f:=fun v => m-2-W v) (subset_univ S)
  rw [← mul_sum] at b
  omega

/-- Each job can forbid positions depending on earlier choices.
Use disjoint blocks in reverse time for a rooted forest. -/
theorem backwards (b : ℕ → Finset ℕ) (ban : ℕ → (ℕ → ℕ) → Finset ℕ)
    (room : ∀ i f, (ban i f).card < (b i).card)
    (past : ∀ i f g, (∀ j, j < i → f j = g j) → ban i f = ban i g)
    (n : ℕ) : ∃ f : ℕ → ℕ, ∀ i, i < n → f i ∈ b i ∧ f i ∉ ban i f := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨x,hx,hb⟩ := not_subset.mp (fun h : b n ⊆ ban n f =>
      Nat.not_lt_of_le (card_le_card h) (room n f))
    let g := fun i => if i = n then x else f i
    have eq : ∀ i, i < n → g i = f i := by
      intro i hi
      simp [g, Nat.ne_of_lt hi]
    refine ⟨g, fun i hi => ?_⟩
    rw [past i g f (fun j hj => eq j (by omega))]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst i
      simpa [g] using And.intro hx hb
    · rw [eq i e]
      exact hf i e

theorem vetoBlock (r q k m s : ℕ) (hk : k ≤ q) (hr : q ≤ r)
    (slots : 2*r ≤ s + q + k) (roots : 2*r + 2 ≤ m+s+k) :
    r-k + (r-q) ≤ s ∧ q-k+1 + (k+1) + (r-k + (r-q)) ≤ m+s := by
  omega

theorem reroot (M r j f : ℕ) (hm : 2 ≤ M) (many : M*f ≤ r)
    (heavy : j < f) :
    M + 2*j - 1 ≤ r ∧ 2*(M+j-1)+1 ≤ M+r := by
  have a := Nat.mul_le_mul_left M (show j + 1 ≤ f by omega)
  have b := Nat.mul_le_mul_right j hm
  rw [Nat.mul_add, Nat.mul_one] at a
  omega

theorem changeLeaf (M r d a high : ℕ) (hm : 2 ≤ M) (small : d < a)
    (loads : high + (M-1)*a ≤ r) (h : a ≤ high) :
    high + d ≤ r-1 ∧ 2*d < r + 1 := by
  have e := Nat.mul_le_mul_right a (show 1 ≤ M-1 by omega)
  omega

-- Reuse E743.Pivot.mass and interval, Rank.lean at afac88737994a5e9805ffef6bbf36b7286101d01.
section
variable [DecidableEq I] (w : I → ℕ)
omit [DecidableEq I] in
theorem mass (T : Finset I) (pos : ∀ i ∈ T, 0 < w i) :
    T.card ≤ ∑ i ∈ T, w i := by
  simpa using (sum_le_sum (s := T) (f := fun _ => 1) (g := w) pos)

theorem interval (T : Finset I) (pos : ∀ i ∈ T, 0 < w i)
    (light : (∑ i ∈ T, w i) < 2*T.card)
    (a : ℕ) (ha : a ≤ ∑ i ∈ T, w i) :
    ∃ B ⊆ T, ∑ i ∈ B, w i = a := by
  induction T using Finset.strongInductionOn generalizing a with
  | _ T ih =>
    obtain ⟨j,hj,high⟩ := exists_max_image T w (card_pos.mp (by omega))
    have count := card_erase_of_mem hj
    have total := sum_erase_add T w hj
    have pj := pos j hj
    have small := erase_ssubset hj
    have pe : ∀ i ∈ T.erase j, 0 < w i := fun i h => pos i (mem_of_mem_erase h)
    have m := mass w _ pe
    by_cases z : a = 0
    · exact ⟨∅,empty_subset _,by simp [z]⟩
    by_cases l : (T.erase j).card = 0
    · exact ⟨T,Subset.rfl,by omega⟩
    have bound : (∑ i ∈ T.erase j, w i) < 2*(T.erase j).card := by
      by_cases p : w j ≥ 2
      · omega
      have u : ∀ i ∈ T.erase j, w i ≤ 1 := fun i h =>
        (high i (mem_of_mem_erase h)).trans (by omega)
      have v := sum_le_sum u
      simp at v
      omega
    by_cases a1 : a ≤ ∑ i ∈ T.erase j, w i
    · obtain ⟨B,b,e⟩ := ih _ small pe bound a a1
      exact ⟨B,b.trans (erase_subset _ _),e⟩
    obtain ⟨B,b,e⟩ := ih _ small pe bound (a - w j) (by omega)
    have jB : j ∉ B := fun h => (mem_erase.mp (b h)).1 rfl
    refine ⟨insert j B,insert_subset hj (b.trans (erase_subset _ _)),?_⟩
    rw [sum_insert jB,e]
    omega

end

theorem prepay [Fintype V] [DecidableEq I] (m : ℕ)
    (C : V → Finset I) (w : V → I → ℕ) (W : V → ℕ) (hm : 3 ≤ m)
    (pos : ∀ v, ∀ i ∈ C v, 0 < w v i)
    (count : ∀ v, ∑ i ∈ C v, w v i = W v)
    (total : (∑ v, W v) + 2*(m-2) = 2*∑ v, (C v).card)
    (excess : (∑ v, (m-2 - W v)) = m-2) :
    ∃ v, ∀ k : ℕ, 3*k ≤ 2*(m-2)+2 → ∃ B ⊆ C v, ∑ i ∈ B, w v i = k := by
  have le : ∀ v, (C v).card ≤ W v := fun v => (count v) ▸ mass (w v) _ (pos v)
  obtain ⟨v,hv,h⟩ := rich m W (fun v => (C v).card) hm le total excess
  refine ⟨v,fun k hk => interval (w v) (C v) (pos v) ?_ k ?_⟩
  · rw [count]
    exact hv
  · rw [count]
    omega

/-- A lower bound on the number of previously occupied pairs released
by smaller rows. Each upper row contributes at most its edge budget. -/
theorem release [DecidableEq V] (F B : Finset V) (rows : Finset I)
    (take : I → Finset V) (cost : I → ℕ)
    (covered : F ⊆ B ∪ rows.biUnion take)
    (cap : ∀ i ∈ rows, (take i).card ≤ cost i) :
    F.card ≤ B.card + ∑ i ∈ rows, cost i := by
  exact (card_le_card covered).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum cap)) _))

end CoreEntry
