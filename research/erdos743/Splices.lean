import Mathlib

/-!
# Replacing disjoint neighbourhoods in tree rows
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, Erdős 743.
The leaves and internal vertices of a row belong to the original tree.
Only their images change. Boundary availability is an explicit hypothesis.
-/

namespace E743.Splices
open Finset
variable {A U : Type}

/-- A repeated internal degree d together with leaves pays every load
up to twice the number of slots, using at most one centre in each row. -/
theorem payment (m d n : ℕ) (hd : 3 ≤ d) (size : 3*d ≤ m) (cap : n ≤ 2*m) :
    ∃ blocks units : ℕ, blocks + units ≤ m ∧ d*blocks + units = n := by
  refine ⟨n/d,n%d,?_,Nat.div_add_mod n d⟩
  have h := Nat.mod_lt n (by omega : 0 < d)
  have h' : 3*(n/d) ≤ n := le_trans (Nat.mul_le_mul_right _ hd) (Nat.mul_div_le n d)
  omega

theorem paired (m n : ℕ) (even : 2 ∣ n) (cap : n ≤ 2*m) :
    ∃ blocks : ℕ, blocks ≤ m ∧ 2*blocks = n := by
  obtain ⟨b,rfl⟩ := even
  exact ⟨b,by omega,rfl⟩

/-- Many disjoint choices per row give a bounded hit multiplicity when
assigning bundles through a map with bounded fibers. -/
theorem bundles {I J : Type} [Fintype I] [DecidableEq U]
    (P : J → Finset U) (r : I → J) (s : ℕ) [DecidableEq J]
    (sep : ∀ i j v, v ∈ P i → v ∈ P j → i = j)
    (freq : ∀ j, (univ.filter fun i => r i = j).card ≤ s) (v : U) :
    (univ.filter fun i => v ∈ P (r i)).card ≤ s := by
  by_cases h : ∃ j, v ∈ P j
  · obtain ⟨j,hj⟩ := h
    apply le_trans _ (freq j)
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,sep _ _ _ (mem_filter.mp hi).2 hj⟩
  push Not at h
  simp [h]

/-- Distinct choices for the independent layer at distance two.
All possible boundary neighbours, including the prescribed parent,
are accounted for in the candidate sets. -/
theorem freshLayer [Fintype A] [DecidableEq U] (C : A → Finset U)
    (enough : ∀ a, Fintype.card A ≤ (C a).card) :
    ∃ f : A → U, Function.Injective f ∧ ∀ a, f a ∈ C a := by
  apply (all_card_le_biUnion_card_iff_existsInjective' C).mp
  intro F
  by_cases h : F = ∅
  · simp [h]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr h
  exact (card_le_univ _).trans ((enough a).trans
    (card_le_card (subset_biUnion_of_mem C ha)))

/-- Preassign the centres and their neighbours, and keep the exterior
fixed. Only the independent middle layer D remains to be embedded.
Each candidate must connect to every prescribed neighbour by a fresh
edge of the reserve. The output is a simple embedding of the same graph. -/
theorem splice [DecidableEq A] [Fintype A] [DecidableEq U] (T : SimpleGraph A)
    (D : Finset A)
    (base : A → U) (C : D → Finset U)
    (old red : U → U → Prop)
    (indep : ∀ a ∈ D, ∀ b ∈ D, ¬ T.Adj a b)
    (fixed : ∀ a ∉ D, ∀ b ∉ D, base a = base b → a = b)
    (stock : ∀ a, Fintype.card D ≤ (C a).card)
    (unused : ∀ a, ∀ u ∈ C a, ∀ b ∉ D, u ≠ base b)
    (adj : ∀ a : D, ∀ u ∈ C a, ∀ b, T.Adj a b → red u (base b))
    (sym : ∀ x y, red x y → red y x)
    (retained : ∀ a ∉ D, ∀ b ∉ D, T.Adj a b → old (base a) (base b)) :
    ∃ f : A → U, Function.Injective f ∧ (∀ a ∉ D, f a = base a) ∧
      ∀ a b, T.Adj a b →
        (if a ∈ D ∨ b ∈ D then red (f a) (f b) else old (f a) (f b)) := by
  classical
  obtain ⟨g,inj,hg⟩ := freshLayer C stock
  let f := fun a => if h : a ∈ D then g ⟨a,h⟩ else base a
  have onD {a : A} (ha : a ∈ D) : f a = g ⟨a,ha⟩ := dif_pos ha
  have offD {a : A} (ha : a ∉ D) : f a = base a := dif_neg ha
  refine ⟨f,?_,fun _ h => offD h,?_⟩
  · intro a b h
    by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
    · rw [onD ha,onD hb] at h
      exact congrArg Subtype.val (inj h)
    · rw [onD ha,offD hb] at h
      exact (unused _ _ (hg _) b hb h).elim
    · rw [offD ha,onD hb] at h
      exact (unused _ _ (hg _) a ha h.symm).elim
    · rw [offD ha,offD hb] at h
      exact fixed a ha b hb h
  intro a b h
  by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
  · exact (indep _ ha _ hb h).elim
  · rw [if_pos (Or.inl ha),onD ha,offD hb]
    exact adj ⟨a,ha⟩ _ (hg _) b h
  · rw [if_pos (Or.inr hb),offD ha,onD hb]
    exact sym _ _ (adj ⟨b,hb⟩ _ (hg _) a h.symm)
  rw [if_neg (not_or.mpr ⟨ha,hb⟩),offD ha,offD hb]
  exact retained a ha b hb h

end E743.Splices
