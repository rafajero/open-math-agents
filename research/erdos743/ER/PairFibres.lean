import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Range

/-!
Rafael Jerônimo de Lima e Silva and OpenAI Codex. E743 ER11.
Selection over a common family of primary rows, then long sides, short sides
and singletons. The geometric lists are hypotheses. The escape argument is
from ER10, TypedSelection.lean.
-/

namespace E743.ER11

open Finset
variable {R : Type*} [DecidableEq R]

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

def Valid (n : ℕ) (F : Finset R) (L : ℕ → Set (Finset R)) (x : ℕ → Finset R) : Prop :=
  (∀ j < n, x j ∈ L j ∧ Disjoint (x j) F) ∧
  ∀ i < n, ∀ j < n, i ≠ j → Disjoint (x i) (x j)

def Supply (L : ℕ → Set (Finset R)) (j c k : ℕ) : Prop :=
  ∃ u : Fin k → Finset R, (∀ a, u a ∈ L j ∧ (u a).card ≤ c) ∧
    ∀ a b, a ≠ b → Disjoint (u a) (u b)

theorem schedule (F : Finset R) (L : ℕ → Set (Finset R)) (n : ℕ) (w b : ℕ → ℕ)
    (k : ℕ → ℕ) (start : F.card ≤ b 0)
    (step : ∀ j < n, b j + w j ≤ b (j+1))
    (lists : ∀ j < n, b j < k j ∧ Supply L j (w j) (k j)) :
    ∃ x, Valid n F L x ∧ (F ∪ (range n).biUnion x).card ≤ b n := by
  induction n with
  | zero => exact ⟨fun _ => ∅, by simp [Valid], by simpa using start⟩
  | succ n ih =>
    obtain ⟨x,hx,bound⟩ := ih (fun j hj => step j (by omega)) (fun j hj => lists j (by omega))
    obtain ⟨room,u,hu,hd⟩ := lists n (by omega)
    obtain ⟨a,ha⟩ := escape u hd _ (lt_of_le_of_lt bound room)
    have fresh (i : ℕ) (hi : i < n) : Disjoint (u a) (x i) :=
      Finset.disjoint_left.mpr fun _ hz hzi => Finset.disjoint_left.mp ha hz
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,mem_range.mpr hi,hzi⟩))
    let y := Function.update x n (u a)
    have old (i : ℕ) (hi : i ≠ n) : y i = x i := Function.update_of_ne hi _ _
    have last : y n = u a := Function.update_self _ _ _
    refine ⟨y,⟨?_,?_⟩,?_⟩
    · intro j hj
      by_cases e : j = n
      · rw [e,last]
        exact ⟨(hu a).1, Finset.disjoint_left.mpr fun _ hz hb =>
          Finset.disjoint_left.mp ha hz (Finset.mem_union_left _ hb)⟩
      rw [old j e]
      exact hx.1 j (by omega)
    · intro i hi j hj ne
      by_cases e : i = n
      · subst i
        rw [last,old j ne.symm]
        exact fresh j (by omega)
      rw [old i e]
      by_cases h : j = n
      · rw [h,last]
        exact (fresh i (by omega)).symm
      rw [old j h]
      exact hx.2 i (by omega) j (by omega) ne
    · have sub : F ∪ (range (n+1)).biUnion y ⊆ (F ∪ (range n).biUnion x) ∪ u a := by
        intro z hz
        rcases mem_union.mp hz with hh | hh
        · exact mem_union_left _ (mem_union_left _ hh)
        obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hh
        by_cases h : i = n
        · rw [h,last] at hzi
          exact mem_union_right _ hzi
        rw [old i h] at hzi
        have hin := mem_range.mp hi
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),hzi⟩))
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        ((Nat.add_le_add bound (hu a).2).trans (step n (by omega))))

def budget (t d i : ℕ) := t + 4 * min i (2*d) + 5 * (i - 2*d)
def cost (d i : ℕ) := if i < 2*d then 4 else 5
def capacity (t d i : ℕ) :=
  if i < d then 3*t else if i < 2*d then 5*t else 6*t-2*d-4

theorem numeric (t d i : ℕ) (hd : 2*d ≤ t) (hi : i < t) :
    budget t d i + cost d i ≤ budget t d (i+1) ∧ budget t d i < capacity t d i := by
  unfold budget cost capacity
  split_ifs <;> omega

theorem widths (t d S : ℕ) (hd : 2*d ≤ t) (hs : 192*t ≤ S) :
    d ≤ S/384 ∧ 3*t ≤ S/64 ∧ 5*t ≤ (5*S)/192 := by omega

theorem uniform (t d S : ℕ) (hs : 384 ≤ S) (h : 288*t ≤ S+240) :
    192*t ≤ S ∧ 6*t-2*d-4 ≤ 1+S/48 := by omega

theorem staged (t d : ℕ) (hd : 2*d ≤ t) (F : Finset R) (hf : F.card ≤ t-d)
    (P : ℕ → Set (Finset R)) (L : (ℕ → Finset R) → ℕ → Set (Finset R))
    (primary : ∀ i < d, Supply P i 1 d)
    (sides : ∀ p, Valid d ∅ P p → ∀ i < t, Supply (L p) i (cost d i) (capacity t d i)) :
    ∃ p x, Valid d ∅ P p ∧ Valid t (F ∪ (range d).biUnion p) (L p) x := by
  obtain ⟨p,hp,bp⟩ := schedule ∅ P d (fun _ => 1) id (fun _ => d)
    (by simp) (by intros; exact Nat.le_refl _) (fun i hi => ⟨hi, primary i hi⟩)
  simp only [empty_union,id_eq] at bp
  have h0 : (F ∪ (range d).biUnion p).card ≤ budget t d 0 := by
    apply (card_union_le _ _).trans
    simp only [budget]
    omega
  obtain ⟨x,hx,_⟩ := schedule _ (L p) t (cost d) (budget t d) (capacity t d)
    h0 (fun i hi => (numeric t d i hd hi).1)
    (fun i hi => ⟨(numeric t d i hd hi).2,sides p hp i hi⟩)
  exact ⟨p,x,hp,hx⟩

end E743.ER11
