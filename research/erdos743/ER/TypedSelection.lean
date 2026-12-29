import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
Rafael Jerônimo de Lima e Silva and OpenAI Codex. E743 ER10.
Selection with asymmetric costs and prescribed options. Geometry is external.
-/

namespace E743.ER10

open Finset
variable {I R : Type*} [DecidableEq I] [DecidableEq R]

def Compatible (L : I → Set (Finset R)) (F : Finset R)
    (T : Finset I) (x : I → Finset R) : Prop :=
  (∀ i ∈ T, x i ∈ L i ∧ Disjoint (x i) F) ∧
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (x i) (x j)

theorem escape {k : ℕ} (u : Fin k → Finset R)
    (sep : ∀ i j, i ≠ j → Disjoint (u i) (u j))
    (B : Finset R) (room : B.card < k) : ∃ i, Disjoint (u i) B := by
  classical
  by_contra h
  have hit (i : Fin k) : ∃ x : ↥B, x.val ∈ u i := by
    by_contra c
    exact h ⟨i, Finset.disjoint_left.mpr fun x hx hb => c ⟨⟨x,hb⟩,hx⟩⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    have hi := hf i
    rw [he] at hi
    exact Finset.disjoint_left.mp (sep i j hn) hi (hf j)
  have le := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin, Fintype.card_coe] at le
  omega

theorem volume (F : Finset R) (T : Finset I) (x : I → Finset R)
    (w : I → ℕ) (h : ∀ i ∈ T, (x i).card ≤ w i) :
    (F ∪ T.biUnion x).card ≤ F.card + ∑ i ∈ T, w i := by
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add_left
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem extend {L : I → Set (Finset R)} {F : Finset R} {W T : Finset I}
    {x : I → Finset R} (w k : I → ℕ)
    (core : Compatible L F W x) (sub : W ⊆ T)
    (cost : ∀ i ∈ T, ∀ v ∈ L i, v.card ≤ w i)
    (cat : ∀ i ∈ T, i ∉ W → ∃ u : Fin (k i) → Finset R,
      (∀ j, u j ∈ L i) ∧ ∀ a b, a ≠ b → Disjoint (u a) (u b))
    (peel : ∀ S ⊆ T, W ⊂ S → ∃ i ∈ S, i ∉ W ∧
      F.card + (∑ j ∈ S.erase i, w j) < k i) :
    ∃ y, Compatible L F T y ∧ ∀ j ∈ W, y j = x j := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T ⊆ W
    · have eq := Finset.Subset.antisymm h sub
      subst T
      exact ⟨x,core,fun _ _ => rfl⟩
    obtain ⟨i,hi,hw,room⟩ := peel T (Finset.Subset.refl _) ⟨sub,h⟩
    have s : W ⊆ T.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨by rintro rfl; exact hw hj, sub hj⟩
    have small := Finset.erase_subset i T
    obtain ⟨y,hy,eq⟩ := ih (T.erase i) (Finset.erase_ssubset hi) s
      (fun j hj => cost j (small hj)) (fun j hj => cat j (small hj))
      (fun S hs => peel S (Finset.Subset.trans hs small))
    obtain ⟨u,hu,hd⟩ := cat i hi hw
    have bound := volume F (T.erase i) y w
      (fun j hj => cost j (small hj) _ (hy.1 j hj).1)
    obtain ⟨a,ha⟩ := escape u hd _ (lt_of_le_of_lt bound room)
    have fresh : ∀ j ∈ T.erase i, Disjoint (u a) (y j) := by
      intro j hj
      exact Finset.disjoint_left.mpr fun _ hz hzy => Finset.disjoint_left.mp ha hz
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,hzy⟩))
    refine ⟨Function.update y i (u a), ⟨?_,?_⟩,?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j
        rw [Function.update_self]
        exact ⟨hu a, Finset.disjoint_left.mpr fun _ hz hb =>
          Finset.disjoint_left.mp ha hz (Finset.mem_union_left _ hb)⟩
      rw [Function.update_of_ne e]
      exact hy.1 j (Finset.mem_erase.mpr ⟨e,hj⟩)
    · intro j hj l hl ne
      by_cases e : j = i
      · subst j
        rw [Function.update_self, Function.update_of_ne ne.symm]
        exact fresh l (Finset.mem_erase.mpr ⟨ne.symm,hl⟩)
      rw [Function.update_of_ne e]
      have hj' := Finset.mem_erase.mpr ⟨e,hj⟩
      by_cases el : l = i
      · subst l
        rw [Function.update_self]
        exact (fresh j hj').symm
      rw [Function.update_of_ne el]
      exact hy.2 j hj' l (Finset.mem_erase.mpr ⟨el,hl⟩) ne
    · intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp (s hj)).1]
      exact eq j hj

theorem fourBudget (N j : ℕ) (hn : 773 ≤ N) (hj : j < 3) :
    3 + 5*j < 1 + (N-4)/48 ∧ 18 < 1 + 3*(N-4)/128 := by omega

theorem mixedBudget (d t j S : ℕ) (hj : j+2*d < t)
    (hs : 48*(6*t-2*d-5) ≤ S) :
    9*d + (t-d) + 5*j < 1 + S/48 := by omega

theorem upperBudget (N j t : ℕ) (h : j+1 < t)
    (hs : 4 + 48*(6*t-11) ≤ N) (ht : 4 + 256*(t-1) ≤ N) :
    t-1 + 5*j < 1+(N-4)/48 ∧ 6*t-6 < 1+3*(N-4)/128 := by omega

end E743.ER10
