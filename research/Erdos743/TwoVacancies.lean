import Mathlib.Combinatorics.Hall.Finite

/-!
# Two movable vacancies in a system of binary menus

An index is a request, and A i x allows site x for request i. A meeting of
sites means that a single request allows both. Unary requests are permitted.
The conclusions concern fixed menus and require a feasible residual assignment.
-/

namespace TwoVacancies

variable {I V : Type*} {A : I → V → Prop} {f g : I → V} {a b x y : V}

def Binary (A : I → V → Prop) : Prop :=
  ∀ i u v w, A i u → A i v → A i w → u ≠ v → w ≠ u → w = v

def Fits (A : I → V → Prop) (f : I → V) : Prop :=
  Function.Injective f ∧ ∀ i, A i (f i)

def Free (f : I → V) (x : V) : Prop := ∀ i, f i ≠ x

def Pair (A : I → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ ∃ g, Fits A g ∧ Free g x ∧ Free g y

inductive Reach (A : I → V → Prop) (a : V) : V → Prop where
  | refl : Reach A a a
  | step {u v : V} (h : Reach A a u) (i : I) (hu : A i u) (hv : A i v) : Reach A a v

theorem Reach.trans (h : Reach A a x) (k : Reach A x y) : Reach A a y := by
  induction k with
  | refl => exact h
  | step _ i hu hv ih => exact .step ih i hu hv

theorem Reach.symm (h : Reach A a x) : Reach A x a := by
  induction h with
  | refl => exact .refl
  | step _ i hu hv ih => exact Reach.trans (.step .refl i hv hu) ih

theorem Pair.flip (p : Pair A x y) : Pair A y x := by
  obtain ⟨hne, g, hg, hx, hy⟩ := p
  exact ⟨hne.symm, g, hg, hy, hx⟩

/-- Relocate one vacancy while keeping any prescribed second vacancy. -/
theorem slide (small : Binary A) (p : Pair A a b) (h : Reach A a x) : Pair A x b := by
  classical
  induction h with
  | refl => exact p
  | @step u v _ i hu hv ih =>
    by_cases eq : u = v
    · exact eq ▸ ih
    obtain ⟨hne, g, ⟨inj, ok⟩, fu, fb⟩ := ih
    have gi := small i u v (g i) hu hv (ok i) eq (fu i)
    let k := fun j => if j = i then u else g j
    refine ⟨gi ▸ fb i, k, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro j l hjl
      by_cases i₁ : j = i <;> by_cases i₂ : l = i <;> simp [k, i₁, i₂] at hjl ⊢
      · exact False.elim (fu l hjl.symm)
      · exact False.elim (fu j hjl)
      · exact inj hjl
    · intro j
      by_cases hj : j = i
      · simpa [k, hj] using hu
      · simpa [k, hj] using ok j
    · intro j
      by_cases hj : j = i
      · simpa [k, hj] using eq
      · simp only [k, if_neg hj]
        exact fun he => hj (inj (he.trans gi.symm))
    · intro j
      by_cases hj : j = i
      · simpa [k, hj] using hne
      · simpa [k, hj] using fb j

theorem separate (small : Binary A) (p : Pair A a b) : ¬ Reach A a b :=
  fun h => (slide small p h).1 rfl

theorem joint (small : Binary A) (p : Pair A a b) (hx : Reach A a x)
    (hy : Reach A b y) : Pair A x y :=
  (slide small (slide small p hx).flip hy).flip

variable [Fintype I]

/-- A vacancy cannot enter a previously full component, even for larger menus. -/
theorem source_of_free (hf : Fits A f) (hg : Fits A g) (hx : Free g x) :
    ∃ z, Free f z ∧ Reach A z x := by
  classical
  by_contra! bad
  let S := Finset.univ.filter fun i => Reach A (f i) x
  have cover : ∀ z, Reach A z x → z ∈ S.image f := by
    intro z hz
    have h : ¬ Free f z := fun h => bad z h hz
    unfold Free at h
    push Not at h
    obtain ⟨i, rfl⟩ := h
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
  have sub : S.image g ⊆ S.image f := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact cover _ (Reach.trans (.step .refl i (hg.2 i) (hf.2 i)) (Finset.mem_filter.mp hi).2)
  have eq : S.image g = S.image f := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_image_of_injective _ hf.1, Finset.card_image_of_injective _ hg.1]
  have h := cover x .refl
  rw [← eq] at h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact hx i hi

/-- Starting with exactly two vacancies, the entire feasible set of ordered
pairs is a product of the two components and its transpose. -/
theorem pair_iff (small : Binary A) (hf : Fits A f) (ab : a ≠ b)
    (holes : ∀ z, Free f z ↔ z = a ∨ z = b) :
    Pair A x y ↔
      (Reach A a x ∧ Reach A b y) ∨ (Reach A b x ∧ Reach A a y) := by
  have p : Pair A a b := ⟨ab, f, hf, (holes a).2 (.inl rfl), (holes b).2 (.inr rfl)⟩
  constructor
  · intro q
    have sep := separate small q
    obtain ⟨_, g, hg, hx, hy⟩ := q
    obtain ⟨u, hu, ux⟩ := source_of_free hf hg hx
    obtain ⟨v, hv, vy⟩ := source_of_free hf hg hy
    rcases (holes u).mp hu with rfl | rfl <;> rcases (holes v).mp hv with rfl | rfl
    · exact False.elim (sep (ux.symm.trans vy))
    · exact .inl ⟨ux, vy⟩
    · exact .inr ⟨ux, vy⟩
    · exact False.elim (sep (ux.symm.trans vy))
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact joint small p hx hy
    · exact joint small p.flip hx hy

/-- The new request uses menu E. The last request may use any remaining site. -/
theorem admit_iff (small : Binary A) (hf : Fits A f) (ab : a ≠ b)
    (holes : ∀ z, Free f z ↔ z = a ∨ z = b) (E : V → Prop) :
    (∃ u v, E u ∧ Pair A u v) ↔ ∃ u, E u ∧ (Reach A a u ∨ Reach A b u) := by
  constructor
  · rintro ⟨u, v, hu, p⟩
    refine ⟨u, hu, ?_⟩
    rcases (pair_iff small hf ab holes).mp p with h | h
    · exact .inl h.1
    · exact .inr h.1
  · rintro ⟨u, hu, ha | hb⟩
    · exact ⟨u, b, hu, (pair_iff small hf ab holes).mpr (.inl ⟨ha, .refl⟩)⟩
    · exact ⟨u, a, hu, (pair_iff small hf ab holes).mpr (.inr ⟨hb, .refl⟩)⟩

/-- An actual bijective allocation of the temporary problem. Forget the last
two requests, retaining the original indices even if two menus coincide. -/
abbrev keep (B : Option (Option I) → V) (i : I) : V := B (some (some i))

omit [Fintype I] in
theorem erase (B : Option (Option I) → V) (bij : Function.Bijective B) :
    B none ≠ B (some none) ∧
      ∀ z, Free (keep B) z ↔ z = B none ∨ z = B (some none) := by
  refine ⟨(fun h => by cases bij.1 h), ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨t, rfl⟩ := bij.2 z
    rcases t with _ | (_ | i)
    · exact .inl rfl
    · exact .inr rfl
    · exact False.elim (hz i rfl)
  · rintro (rfl | rfl) i eq <;> cases bij.1 eq

omit [Fintype I] in
theorem restore_iff :
    (∃ H : Option (Option I) → V, Function.Injective H ∧ H none = x ∧
      H (some none) = y ∧ ∀ i, A i (keep H i)) ↔ Pair A x y := by
  constructor
  · rintro ⟨H, inj, rfl, rfl, ok⟩
    refine ⟨(fun h => by cases inj h), keep H, ⟨?_, ok⟩, ?_, ?_⟩
    · intro i j h
      simpa using inj h
    · intro i h
      cases inj h
    · intro i h
      cases inj h
  · rintro ⟨ne, g, ⟨inj, ok⟩, fx, fy⟩
    let H : Option (Option I) → V
      | none => x
      | some none => y
      | some (some i) => g i
    refine ⟨H, ?_, rfl, rfl, ok⟩
    intro u v
    rcases u with _ | (_ | i) <;> rcases v with _ | (_ | j) <;>
      simp [H, ne, ne.symm, fx _, fy _, Ne.symm (fx _), Ne.symm (fy _), inj.eq_iff]

/-- Complete insertion criterion, including erasure of the temporary choice
and actual reinsertion of the exceptional request and the unrestricted one. -/
theorem replace_iff (small : Binary A) (B : Option (Option I) → V)
    (bij : Function.Bijective B) (ok : ∀ i, A i (keep B i)) (E : V → Prop) :
    (∃ H : Option (Option I) → V, Function.Injective H ∧ E (H none) ∧
      ∀ i, A i (keep H i)) ↔
    ∃ u, E u ∧ (Reach A (B none) u ∨ Reach A (B (some none)) u) := by
  have hf : Fits A (keep B) := by
    refine ⟨?_, ok⟩
    intro i j h
    simpa using bij.1 h
  obtain ⟨ab, holes⟩ := erase B bij
  rw [← admit_iff small hf ab holes]
  constructor
  · rintro ⟨H, inj, e, hk⟩
    exact ⟨_, _, e, restore_iff.mp ⟨H, inj, rfl, rfl, hk⟩⟩
  · rintro ⟨u, v, e, p⟩
    obtain ⟨H, inj, rfl, _, hk⟩ := restore_iff.mpr p
    exact ⟨H, inj, e, hk⟩

end TwoVacancies
