import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R1

-- Step Erdos743.erdos_743.variants.bounded_degree.R2.H1.R1.H2: hypothesis H2 of reduction Erdos743.erdos_743.variants.bounded_degree.R2.H1.R1
-- Credit: @rafajero
-- Source: Star selection problem posed by @science-prince in reduction #299397.
-- Charge the prescribed incidences separately. Each other incidence is
-- assigned only at a vertex of low current load. Record both ends of each edge.
open Finset

namespace OMA.ReservedStars

open Classical in
theorem pack {n d m : ℕ} (hn : 0 < n)
    (D : SimpleGraph (Fin n)) (L : ℕ) (A W : ℕ → Finset (Fin n)) (h : ℕ → ℕ)
    (hL : 20 * (d+3) ≤ L) (hSq : 200 * (d+3) * m ≤ L^2)
    (hA : ∀ v, 40 * ((range m).filter fun i => v ∈ A i).card ≤ L)
    (hW : ∀ i < m, (A i).card ≤ 3 ∧ h i ≤ d ∧
      L ≤ ((W i).filter fun w => ∀ v ∈ A i, D.Adj w v).card ∧
      ∀ v ∈ W i, L ≤ ((W i).filter (D.Adj v)).card) :
    ∃ (c : ℕ → Fin n) (R : ℕ → Finset (Fin n)),
      (∀ i < m, c i ∈ W i ∧ R i ⊆ W i ∧ (R i).card = h i ∧
        ∀ v ∈ A i ∪ R i, D.Adj (c i) v) ∧
      ∀ i j, i < j → j < m →
        Disjoint ((A i ∪ R i).image (fun v => s(c i, v)))
          ((A j ∪ R j).image (fun v => s(c j, v))) := by
  let load := fun (k : ℕ) (v : Fin n) => ((range k).filter fun i => v ∈ A i).card
  have aux (k : ℕ) (hk : k ≤ m) :
      ∃ (c : ℕ → Fin n) (R : ℕ → Finset (Fin n)) (U : Fin n → Finset (Fin n)),
        (∀ v, 10 * (U v).card ≤ L + 10 * load k v) ∧
        (∑ v, (U v).card) ≤ 2 * (d+3) * k ∧
        (∀ i < k, ∀ v ∈ A i ∪ R i, v ∈ U (c i) ∧ c i ∈ U v) ∧
        (∀ i < k, c i ∈ W i ∧ R i ⊆ W i ∧ (R i).card = h i ∧
          ∀ v ∈ A i ∪ R i, D.Adj (c i) v) ∧
        ∀ i j, i < j → j < k →
          Disjoint ((A i ∪ R i).image (fun v => s(c i, v)))
            ((A j ∪ R j).image (fun v => s(c j, v))) := by
    induction k with
    | zero =>
      exact ⟨fun _ => ⟨0, hn⟩, fun _ => ∅, fun _ => ∅, by simp⟩
    | succ k ih =>
      have km : k < m := hk
      obtain ⟨c, R, U, hu, ht, old, good, sep⟩ := ih km.le
      obtain ⟨ha, hh, hc, hw⟩ := hW k km
      have cap (v : Fin n) : (U v).card ≤ L / 8 := by
        have hsub : load k v ≤ load m v :=
          card_le_card (filter_subset_filter _ (range_mono km.le))
        have hv : 40 * load m v ≤ L := hA v
        have := hu v
        omega
      let T := univ.filter fun v => L < 20 * (U v).card
      have small : 5 * T.card ≤ L := by
        have hb : L * T.card ≤ 20 * (∑ v, (U v).card) := by
          calc
            L * T.card = ∑ _v ∈ T, L := by simp [Nat.mul_comm]
            _ ≤ ∑ v ∈ T, 20 * (U v).card :=
              sum_le_sum fun v hv => (mem_filter.mp hv).2.le
            _ = 20 * ∑ v ∈ T, (U v).card := by rw [mul_sum]
            _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
        apply Nat.le_of_mul_le_mul_left (c := L) _ (by omega)
        have hh' := ht.trans (Nat.mul_le_mul_left _ km.le)
        rw [sq] at hSq
        rw [Nat.mul_left_comm]
        have hmul : 100 * (2 * (d+3) * m) = 200 * (d+3) * m := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        omega
      let B := T ∪ (A k).biUnion U
      have hB : B.card < L := by
        have hb : ((A k).biUnion U).card ≤ 3 * (L / 8) := calc
          _ ≤ ∑ v ∈ A k, (U v).card := card_biUnion_le
          _ ≤ ∑ _v ∈ A k, L / 8 := sum_le_sum fun v _ => cap v
          _ = (A k).card * (L / 8) := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ ha
        exact lt_of_le_of_lt (card_union_le _ _) (by omega)
      let C := (W k).filter fun w => ∀ v ∈ A k, D.Adj w v
      have ex : (C \ B).Nonempty := by
        have := le_card_sdiff B C
        have : L ≤ C.card := hc
        apply card_pos.mp
        omega
      obtain ⟨x, hx⟩ := ex
      obtain ⟨hxC, hxB⟩ := mem_sdiff.mp hx
      obtain ⟨hxW, hxA⟩ := mem_filter.mp hxC
      have cool (v : Fin n) (hv : v ∉ T) : 20 * (U v).card ≤ L := by
        exact le_of_not_gt fun ht' => hv (mem_filter.mpr ⟨mem_univ _, ht'⟩)
      have hxU := cool x fun hv => hxB (mem_union_left _ hv)
      let Y := (W k).filter (D.Adj x)
      have hY : h k ≤ (Y \ (T ∪ U x)).card := by
        have : L ≤ Y.card := hw x hxW
        have hcard := card_union_le T (U x)
        exact le_trans (by omega) (le_card_sdiff (T ∪ U x) Y)
      obtain ⟨F, hF, hsize⟩ := exists_subset_card_eq hY
      have hFW : F ⊆ W k := fun v hv =>
        (mem_filter.mp (mem_sdiff.mp (hF hv)).1).1
      let S := A k ∪ F
      have hS : S.card ≤ d+3 := le_trans (card_union_le _ _) (by omega)
      have adj : ∀ v ∈ S, D.Adj x v := by
        intro v hv
        rcases mem_union.mp hv with h₁|h₂
        · exact hxA v h₁
        · exact (mem_filter.mp (mem_sdiff.mp (hF h₂)).1).2
      have fresh (v : Fin n) (hv : v ∈ S) : ¬(v ∈ U x ∧ x ∈ U v) := by
        rintro ⟨hvx, hxv⟩
        rcases mem_union.mp hv with h₁|h₂
        · exact hxB (mem_union_right _ (mem_biUnion.mpr ⟨v, h₁, hxv⟩))
        · exact (mem_sdiff.mp (hF h₂)).2 (mem_union_right _ hvx)
      let V := fun v => (U v ∪ (if v = x then S else ∅)) ∪
        (if v ∈ S then {x} else ∅)
      have inc (v : Fin n) : (V v).card ≤ (U v).card +
          (if v = x then S.card else 0) + (if v ∈ S then 1 else 0) := by
        apply le_trans (card_union_le _ _)
        apply Nat.add_le_add
        · simpa only [apply_ite Finset.card, card_empty] using
            card_union_le (U v) (if v = x then S else ∅)
        · simp only [apply_ite Finset.card, card_singleton, card_empty, le_refl]
      have mono (v : Fin n) : U v ⊆ V v :=
        fun _ hv => mem_union_left _ (mem_union_left _ hv)
      let c' := Function.update c k x
      let R' := Function.update R k F
      have prev (i : ℕ) (hi : i < k) : c' i = c i ∧ R' i = R i := by
        simp [c', R', hi.ne]
      have last : c' k = x ∧ R' k = F := by simp [c', R']
      refine ⟨c', R', V, ?_, ?_, ?_, ?_, ?_⟩
      · intro v
        have e : load (k+1) v = load k v + if v ∈ A k then 1 else 0 := by
          by_cases hv : v ∈ A k <;> simp [load, range_add_one, filter_insert, hv]
        have hv := inc v
        have hu' := hu v
        by_cases he : v = x
        · subst v
          have hxS : x ∉ S := fun hvS => (adj x hvS).ne rfl
          rw [if_pos rfl, if_neg hxS] at hv
          omega
        by_cases ha' : v ∈ A k
        · split_ifs at hv e <;> omega
        by_cases hvs : v ∈ S
        · have hvF := (mem_union.mp hvs).resolve_left ha'
          have hvU := cool v fun ht' => (mem_sdiff.mp (hF hvF)).2 (mem_union_left _ ht')
          split_ifs at hv
          omega
        · split_ifs at hv e
          omega
      · have hsum := sum_le_sum (s := univ) (fun v _ => inc v)
        rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at hsum
        simp only [sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter,
          univ_inter, filter_eq', mem_univ, if_true, card_singleton, one_mul] at hsum
        rw [Nat.mul_succ]
        omega
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
        · rw [(prev i hlt).1, (prev i hlt).2]
          exact fun v hv => ⟨mono _ (old i hlt v hv).1, mono _ (old i hlt v hv).2⟩
        · rw [last.1, last.2]
          intro v hv
          change v ∈ S at hv
          exact ⟨mem_union_left _ (mem_union_right _ (by simpa using hv)),
            mem_union_right _ (by simp [hv])⟩
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
        · rw [(prev i hlt).1, (prev i hlt).2]
          exact good i hlt
        · rw [last.1, last.2]
          exact ⟨hxW, hFW, hsize, adj⟩
      · intro i j hij hj
        have hi : i < k := by omega
        rw [(prev i hi).1, (prev i hi).2]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
        · rw [(prev j hlt).1, (prev j hlt).2]
          exact sep i j hij hlt
        · rw [last.1, last.2]
          apply disjoint_left.mpr
          intro e he he'
          obtain ⟨v, hv, rfl⟩ := mem_image.mp he
          obtain ⟨w, hw', eq⟩ := mem_image.mp he'
          obtain ⟨h₁, h₂⟩ := old i hi v hv
          apply fresh w hw'
          rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
          · rw [a, b]
            exact ⟨h₁, h₂⟩
          · rw [a, b]
            exact ⟨h₂, h₁⟩
  obtain ⟨c, R, _, _, _, _, good, sep⟩ := aux m le_rfl
  exact ⟨c, R, good, sep⟩

end OMA.ReservedStars

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R1.H2 := by
  intro n d hn D L A W h spec
  obtain ⟨hL, hSq, hA, hW⟩ := spec
  apply OMA.ReservedStars.pack (d := d) hn D L A W h (by omega) _ hA
  · intro i hi
    obtain ⟨ha, hh, _, hc, hw⟩ := hW i hi
    exact ⟨ha.le, hh, hc, hw⟩
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 200 ≤ 1000))
      (Nat.sub_le n 1)).trans hSq
