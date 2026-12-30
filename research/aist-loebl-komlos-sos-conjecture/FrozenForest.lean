/- Erdős 580 OH22, Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Statement by @timlantin, split by @PhantasticUniverse. Building on
OH20.replant and the anchor ordering in XSOI02.4. Auxiliary results only. -/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace E580.OH22
open Finset

/-- Menus depend only on earlier choices. A priority choice is guaranteed
whenever a preferred option survives unused until the end. -/
theorem preferredForest {I V : Type*} [LinearOrder I] [DecidableEq V] [Nonempty V]
    (s : Finset I) (menu : I → (I → V) → Finset V) (U : Finset V)
    (past : ∀ i ∈ s, ∀ f g : I → V, (∀ j ∈ s, j < i → f j = g j) → menu i f = menu i g)
    (room : ∀ i ∈ s, ∀ f : I → V, (∀ j ∈ s, j < i → f j ∈ menu j f) →
      (s.filter fun j => j < i).card < (menu i f).card) :
    ∃ f : I → V, Set.InjOn f s ∧ (∀ i ∈ s, f i ∈ menu i f) ∧
      ∀ i ∈ s, ∀ z ∈ U, z ∈ menu i f → z ∉ s.image f → f i ∈ U := by
  suffices step : ∀ S ⊆ s, (∀ i ∈ S, ∀ j ∈ s, j < i → j ∈ S) →
      ∃ f : I → V, Set.InjOn f S ∧ (∀ i ∈ S, f i ∈ menu i f) ∧
        ∀ i ∈ S, ∀ z ∈ U, z ∈ menu i f → z ∉ S.image f → f i ∈ U from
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
      have small : (T.image f).card < (menu i f).card := by
        have inc : T ⊆ s.filter (fun j => j < i) :=
          fun j hj => mem_filter.mpr ⟨sub (mem_erase.mp hj).2,lt j hj⟩
        exact lt_of_le_of_lt (card_image_le.trans (card_le_card inc))
          (room i (sub hi) f (fun j hj l => mem j (prev j hj l)))
      obtain ⟨x,hx,fresh,priority⟩ : ∃ x ∈ menu i f, x ∉ T.image f ∧
          ∀ z ∈ U, z ∈ menu i f → z ∉ T.image f → x ∈ U := by
        by_cases ex : ∃ z ∈ U, z ∈ menu i f ∧ z ∉ T.image f
        · obtain ⟨z,hz,mz,nz⟩ := ex
          exact ⟨z,mz,nz,fun _ _ _ _ => hz⟩
        obtain ⟨z,mz,nz⟩ := exists_mem_notMem_of_card_lt_card small
        exact ⟨z,mz,nz,fun y hy my ny => (ex ⟨y,hy,my,ny⟩).elim⟩
      let p := Function.update f i x
      have pi : p i = x := Function.update_self _ _ _
      have pt : ∀ j ∈ T, p j = f j := fun j hj => Function.update_of_ne (lt j hj).ne _ _
      have agree : ∀ k ∈ S, menu k p = menu k f := fun k hk =>
        past k (sub hk) p f (fun j hj l => pt j (prev j hj (lt_of_lt_of_le l (S.le_max' k hk))))
      have apart : ∀ j ∈ T, p j ≠ p i := by
        intro j hj eq
        rw [pt j hj,pi] at eq
        exact fresh (mem_image.mpr ⟨j,hj,eq⟩)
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
        rw [agree j hj]
        rcases casesS j hj with rfl | tj
        · rw [pi]
          exact hx
        · rw [pt j tj]
          exact mem j tj
      · intro j hj z hz mz nz
        rw [agree j hj] at mz
        have old : z ∉ T.image f := by
          intro he
          obtain ⟨k,hk,eq⟩ := mem_image.mp he
          exact nz (mem_image.mpr ⟨k,(mem_erase.mp hk).2,(pt k hk).trans eq⟩)
        rcases casesS j hj with rfl | tj
        · rw [pi]
          exact priority z hz mz old
        · rw [pt j tj]
          exact pairs j tj z hz mz old
    · obtain ⟨v⟩ := ‹Nonempty V›
      refine ⟨fun _ => v, ?_, ?_, ?_⟩ <;> simp [not_nonempty_iff_eq_empty.mp hn]

/-- Frozen and mobile columns spend a single shared budget. -/
theorem jointCharge {J V : Type*} [DecidableEq J] [DecidableEq V]
    (C frozen : Finset J) (outside : Finset V) (child : J → V)
    (active : J → Prop) [DecidablePred active] (h d : ℕ)
    (inj : Set.InjOn child C)
    (early : ∀ j ∈ C, active j → j ∈ frozen → child j ∈ outside)
    (lock : ∀ j ∈ C, active j → j ∉ frozen → child j ∈ outside)
    (budget : outside.card + d ≤ h) : (C.filter active).card + d ≤ h := by
  have inc : (C.filter active).image child ⊆ outside := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨m,t⟩ := mem_filter.mp hj
    exact (em (j ∈ frozen)).elim (early j m t) (lock j m t)
  have le := card_le_card inc
  rw [card_image_of_injOn (inj.mono (filter_subset active C))] at le
  omega

/-- A bound on ordinary branch sizes gives slack without inspecting q. -/
theorem automaticSlack (a q S L B : ℕ) (small : 16*S ≤ a)
    (mass : a ≤ S + L*(a-q)) (bound : 16*L ≤ 15*B)
    (le : q ≤ a) : B*q + a ≤ B*a := by
  have h := Nat.mul_le_mul_right (a-q) bound
  rw [Nat.mul_sub, Nat.mul_sub] at h
  rw [Nat.mul_sub] at mass
  have h₁ := Nat.mul_le_mul_left L le
  have h₂ := Nat.mul_le_mul_left (16*L) le
  have h₃ := Nat.mul_le_mul_left (15*B) le
  simp only [mul_assoc] at h h₂ h₃
  omega

end E580.OH22
