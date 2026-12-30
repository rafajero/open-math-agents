import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite

/-!
# Evacuating physical edge sets in anchored tree packing

Rafael Jerônimo de Lima e Silva with OpenAI Codex, 2026-12-29.

Auxiliary results motivated by the residual tree-packing hypothesis in
@kumagi's reduction of Erdos743.erdos_743.R1.H2.R2.H2 (PR #371723).
The finite Hall theorem is due to the Mathlib contributors.
The same-parent leaf lists come from the earlier contraction argument
of the reconstruction-by-cuts project of the same authors.

The main lemma here is PacketRepair.evacuate. The cut test is evaluated
on the initial lists. An existing injection can be repaired by single-site
changes to unused edges without ever assigning a fresh forbidden edge.
The bound on the number of changes is the number of leaf slots. To clear a
pivot target, freeze all other occupied pairs except those of the good leaves.
Do not count the old pivot edges as available until the pivot has moved.

Physical interpretation requires anchored independent leaves and a common
parent per row, or separate control of within-row injectivity. The earlier
lemmas isolate the forced change of owner at an anchored corner and count
distinct forced physical pairs. The construction of the anchors and the
translation to SimpleGraph embeddings are outside these statements.
These are auxiliary results only. No proof of the conjecture is claimed.
-/

namespace ForcedCorner

variable {V : Type*} [DecidableEq V]

theorem obstruction (y c p q a b : V) (oldPivot : p ∈ ({y} : Finset V))
    (newPivot : q ∈ ({c} : Finset V)) (newLeaf : b ∈ ({y, c} : Finset V))
    (oldSeparate : a ≠ p) (newSeparate : b ≠ q) :
    p = y ∧ q = c ∧ b = y ∧ b ≠ a ∧ b ≠ c := by
  simp only [Finset.mem_singleton] at oldPivot newPivot
  subst p
  subst q
  simp only [Finset.mem_insert, Finset.mem_singleton] at newLeaf
  have eq := newLeaf.resolve_right newSeparate
  exact ⟨rfl, rfl, eq, fun h => oldSeparate (h.symm.trans eq), newSeparate⟩

theorem twoMoves {E : Type*} [DecidableEq E] (S : Finset E)
    (r s u v w : E) (hr : r ∈ S) (hs : s ∈ S) (hrs : r ≠ s)
    (hu : u ∉ S) (hv : v ∉ S) (hw : w ∉ S)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let A := insert v (insert u ((S.erase r).erase s))
    u ∈ A ∧ w ∉ A ∧ insert w (A.erase u) = insert v (insert w ((S.erase r).erase s)) ∧
      A.card = S.card ∧ (insert w (A.erase u)).card = S.card := by
  intro A
  have hsub : (S.erase r).erase s ⊆ S :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hU : u ∉ (S.erase r).erase s := fun h => hu (hsub h)
  have hV : v ∉ insert u ((S.erase r).erase s) := by
    simp only [Finset.mem_insert, Ne.symm huv, false_or]
    exact fun h => hv (hsub h)
  have hs' : s ∈ S.erase r := Finset.mem_erase.mpr ⟨Ne.symm hrs, hs⟩
  have ua : u ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have wa : w ∉ A := by
    simp only [A, Finset.mem_insert, Ne.symm hvw, Ne.symm huw, false_or]
    exact fun h => hw (hsub h)
  have hz : A.card = S.card := by
    dsimp [A]
    rw [Finset.card_insert_of_notMem hV, Finset.card_insert_of_notMem hU,
        Finset.card_erase_add_one hs', Finset.card_erase_add_one hr]
  refine ⟨ua, wa, ?_, hz, ?_⟩
  · ext x
    simp only [A, Finset.mem_insert, Finset.mem_erase]
    grind
  · rw [Finset.card_insert_of_notMem (fun h => wa (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one ua, hz]

end ForcedCorner

namespace RepeatedPairs

/-- Distinct physical pairs forced from one owner to another. -/
theorem lower {I E R : Type*} [DecidableEq E] [DecidableEq R]
    (blocks : Finset I) (edges : Finset E) (pair : I → E) (before after : E → R)
    (inj : Set.InjOn pair (↑blocks : Set I))
    (mem : ∀ i ∈ blocks, pair i ∈ edges)
    (switched : ∀ i ∈ blocks, before (pair i) ≠ after (pair i)) :
    blocks.card ≤ (edges.filter (fun t => before t ≠ after t)).card := by
  rw [← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_filter.mpr ⟨mem i hi, switched i hi⟩

/-- Incidence accounting at one fixed vertex, indexed by mobile slots. -/
theorem balance {I : Type*} (s : Finset I) (d : ℕ) (a f p : I → ℕ)
    (inc : d = ∑ i ∈ s, (a i + (f i + 2 * p i))) :
    d - (∑ i ∈ s, a i) = (∑ i ∈ s, f i) + 2 * ∑ i ∈ s, p i := by
  rw [inc, Finset.sum_add_distrib, Nat.add_sub_cancel_left, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- The two available ways through sites 0 and 7 require occupied pairs. -/
theorem blocked (site : ℕ) (domain : site = 0 ∨ site = 7)
    (used01 used17 : Prop) (taken01 : used01) (taken17 : used17)
    (via0 : site = 0 → ¬ used01) (via7 : site = 7 → ¬ used17) : False := by
  rcases domain with h | h
  · exact via0 h taken01
  · exact via7 h taken17

end RepeatedPairs

/-!
A finite list criterion for vacating a packet of occupied edges.
Each index is a leaf slot. Each resource is a physical edge. The interpretation
requires independent slots and the same parent for all leaves of one row,
or an independent check of compatibility of the row sites.
-/
namespace PacketRepair

open Finset

variable {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]

def Cut (L : I → Finset E) (P : Finset E) : Prop :=
  ∀ B : Finset I, B.card + ((B.biUnion L) ∩ P).card ≤ (B.biUnion L).card

def miss (f g : I → E) : Finset I := univ.filter (fun i => f i ≠ g i)

/-- A history of single-slot updates to unused permitted resources. -/
inductive Runs (L : I → Finset E) (P : Finset E) :
    (I → E) → (I → E) → ℕ → Prop where
  | done (f : I → E) (hf : Function.Injective f) : Runs L P f f 0
  | step {f h : I → E} {k : ℕ} (i : I) (x : E) (hf : Function.Injective f)
      (free : ∀ j, f j ≠ x) (allowed : x ∈ L i \ P)
      (rest : Runs L P (Function.update f i x) h k) : Runs L P f h (k + 1)

omit [DecidableEq I] in
theorem cut_iff (L : I → Finset E) (P : Finset E) :
    Cut L P ↔ ∃ g : I → E, Function.Injective g ∧ ∀ i, g i ∈ L i \ P := by
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i => L i \ P)]
  unfold Cut
  apply forall_congr'
  intro B
  have he : B.biUnion (fun i => L i \ P) = B.biUnion L \ P := by
    ext x
    simp only [mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨i, hi, hx, hp⟩
      exact ⟨⟨i, hi, hx⟩, hp⟩
    · rintro ⟨⟨i, hi, hx⟩, hp⟩
      exact ⟨i, hi, hx, hp⟩
  rw [he]
  have ht := Finset.card_sdiff_add_card_inter (B.biUnion L) P
  omega

omit [DecidableEq I] in
theorem vacant {f g : I → E} (hf : Function.Injective f) (hg : Function.Injective g)
    (P : Finset E) (bad : ∃ i, f i ∈ P) (safe : ∀ i, g i ∉ P) :
    ∃ i, ∀ j, f j ≠ g i := by
  classical
  by_contra h
  have hs : univ.image g ⊆ univ.image f := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    by_contra hn
    exact h ⟨i, fun j he => hn (mem_image.mpr ⟨j, mem_univ j, he⟩)⟩
  have he : univ.image g = univ.image f := Finset.eq_of_subset_of_card_le hs (by
    rw [card_image_of_injective _ hg, card_image_of_injective _ hf])
  obtain ⟨i, hi⟩ := bad
  have hm : f i ∈ univ.image g := he.symm ▸ (mem_image.mpr ⟨i, mem_univ i, rfl⟩ :
    f i ∈ univ.image f)
  obtain ⟨j, _, hj⟩ := mem_image.mp hm
  exact safe j (hj.symm ▸ hi)

omit [Fintype I] [DecidableEq E] in
theorem update_inj {f : I → E} (hf : Function.Injective f) (i : I) (x : E)
    (free : ∀ j, f j ≠ x) : Function.Injective (Function.update f i x) := by
  intro a b hab
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · exact hb.symm
    rw [Function.update_self, Function.update_of_ne hb] at hab
    exact (free b hab.symm).elim
  by_cases hb : b = i
  · subst b
    rw [Function.update_of_ne ha, Function.update_self] at hab
    exact (free a hab).elim
  rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
  exact hf hab

theorem decrease (f g : I → E) (i : I) (h : f i ≠ g i) :
    (miss (Function.update f i (g i)) g).card < (miss f g).card := by
  apply card_lt_card
  constructor
  · intro j hj
    have n := (mem_filter.mp hj).2
    have hji : j ≠ i := by
      intro eq
      subst j
      exact n (Function.update_self _ _ _)
    rw [Function.update_of_ne hji] at n
    exact mem_filter.mpr ⟨mem_univ _, n⟩
  · intro hs
    have hmem := hs (mem_filter.mpr ⟨mem_univ i, h⟩)
    exact (mem_filter.mp hmem).2 (Function.update_self _ _ _)

/-- No simultaneous jump is assumed. Start from an injection whose current
edges are legal or marked for evacuation. No new occupied edge belongs to P. -/
theorem evacuate (L : I → Finset E) (P : Finset E) (cut : Cut L P)
    (f : I → E) (hf : Function.Injective f) (current : ∀ i, f i ∈ L i ∨ f i ∈ P) :
    ∃ h k, Runs L P f h k ∧ Function.Injective h ∧
      (∀ i, h i ∈ L i \ P) ∧ k ≤ Fintype.card I := by
  obtain ⟨g, hg, safe⟩ := (cut_iff L P).mp cut
  suffices aux : ∀ n : ℕ, ∀ a : I → E, Function.Injective a →
      (∀ i, a i ∈ L i ∨ a i ∈ P) → (miss a g).card ≤ n →
      ∃ h k, Runs L P a h k ∧ Function.Injective h ∧ (∀ i, h i ∈ L i \ P) ∧ k ≤ n by
    exact aux _ f hf current (Finset.card_le_univ _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha allowed bound
    by_cases bad : ∃ i, a i ∈ P
    · obtain ⟨i, free⟩ := vacant ha hg P bad (fun j => (mem_sdiff.mp (safe j)).2)
      let b := Function.update a i (g i)
      have hb : Function.Injective b := update_inj ha i _ free
      have ok : ∀ j, b j ∈ L j ∨ b j ∈ P := by
        intro j
        by_cases he : j = i
        · subst j
          left
          simpa only [b, Function.update_self] using (mem_sdiff.mp (safe i)).1
        · simpa only [b, Function.update_of_ne he] using allowed j
      have less : (miss b g).card < n := lt_of_lt_of_le (decrease a g i (free i)) bound
      obtain ⟨h, k, path, inj, fin, hk⟩ := ih _ less b hb ok le_rfl
      exact ⟨h, k+1, Runs.step i _ ha free (safe i) path, inj, fin, by omega⟩
    · refine ⟨a, 0, Runs.done a ha, ha, ?_, Nat.zero_le _⟩
      intro j
      have hn : a j ∉ P := fun h => bad ⟨j,h⟩
      exact mem_sdiff.mpr ⟨(allowed j).resolve_right hn, hn⟩

end PacketRepair
