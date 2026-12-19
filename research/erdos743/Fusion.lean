import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push
import Mathlib.Logic.Equiv.Basic

/-!
# Component switches in edge packings
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.

Local coordinates of a swap are the pairs of edges xz, yz, with x,y fixed.
Marks are incidences, so different marks can have the same owner.
The profile and the existence of a suitable base are separate hypotheses.
-/
namespace E743.Fusion

variable {I Z : Type}

/-- Occupancy on the first port after switching the selected colours. -/
def atLeft (a b : Option I) (s : I → Bool) (i : I) : Prop :=
  if s i then b = some i else a = some i

def noOverlap (a b : Option I) (s : I → Bool) : Prop :=
  ∀ i j, atLeft a b s i → atLeft a b s j → i = j

def agree (a b : Option I) (s : I → Bool) : Prop :=
  ∀ i j, a = some i → b = some j → s i = s j

theorem collision (a b : Option I) (s : I → Bool) :
    noOverlap a b s ∧ noOverlap b a s ↔ agree a b s := by
  unfold noOverlap atLeft agree
  cases a <;> cases b <;> grind

theorem mark (i : I) (s : I → Bool) :
    ((∃ j, atLeft none (some i) s j) ↔ s i = true) ∧
    ((∃ j, atLeft (some i) none s j) ↔ s i = false) := by
  simp [atLeft, ite_prop_iff_or]

variable (A B : Z → Option I)

def link (i j : I) : Prop := ∃ z, A z = some i ∧ B z = some j
abbrev together := Relation.EqvGen (link A B)
def legal (s : I → Bool) : Prop := ∀ z, agree (A z) (B z) s
def banned (i : I) : Prop :=
  ∃ z, (A z = some i ∧ B z = none) ∨ (B z = some i ∧ A z = none)
def neutral (s : I → Bool) : Prop :=
  ∀ z, noOverlap (A z) (B z) s ∧ noOverlap (B z) (A z) s ∧
    ((∃ i, atLeft (A z) (B z) s i) ↔ A z ≠ none) ∧
    ((∃ i, atLeft (B z) (A z) s i) ↔ B z ≠ none)

theorem components (s : I → Bool) :
    legal A B s ↔ ∀ i j, together A B i j → s i = s j := by
  constructor
  · intro h i j e
    induction e with
    | rel i j e =>
      obtain ⟨z, hi, hj⟩ := e
      exact h z i j hi hj
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  · intro h z i j hi hj
    exact h i j (.rel _ _ ⟨z, hi, hj⟩)

theorem preparation (s : I → Bool) :
    neutral A B s ↔ (∀ i j, together A B i j → s i = s j) ∧
      ∀ i, banned A B i → s i = false := by
  rw [← components]
  constructor
  · intro h
    refine ⟨fun z => (collision _ _ _).mp ⟨(h z).1, (h z).2.1⟩, ?_⟩
    rintro i ⟨z, ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩
    · have t := (h z).2.2.1
      rw [h₁,h₂,(mark i s).2] at t
      exact t.mpr (by simp)
    · have t := (h z).2.2.2
      rw [h₁,h₂,(mark i s).2] at t
      exact t.mpr (by simp)
  · rintro ⟨h,f⟩ z
    have g := h z
    obtain ⟨l,r⟩ := (collision _ _ _).mpr g
    refine ⟨l,r,?_⟩
    cases e : A z with
    | none =>
      cases d : B z with
      | none => simp [atLeft]
      | some j => simp [(mark j s).1,(mark j s).2,f j ⟨z,Or.inr ⟨d,e⟩⟩]
    | some i =>
      cases d : B z with
      | none => simp [(mark i s).1,(mark i s).2,f i ⟨z,Or.inl ⟨e,d⟩⟩]
      | some j =>
        have m := g i j e d
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
        cases u : s i
        · exact ⟨⟨i, by simp [atLeft,u]⟩, j, by simp [atLeft,← m,u]⟩
        · exact ⟨⟨j, by simp [atLeft,← m,u]⟩, i, by simp [atLeft,u]⟩

theorem split (i j : I) :
    (∃ s, legal A B s ∧ s i ≠ s j) ↔ ¬ together A B i j := by
  classical
  constructor
  · rintro ⟨s,h,d⟩ e
    exact d ((components A B s).mp h i j e)
  · intro d
    refine ⟨fun k => decide (together A B i k), ?_, ?_⟩
    · intro z x y hx hy
      have h : together A B x y := .rel x y ⟨z,hx,hy⟩
      have e : together A B i x ↔ together A B i y :=
        ⟨fun a => .trans _ _ _ a h, fun a => .trans _ _ _ a (.symm _ _ h)⟩
      simp only [e]
    · have r : together A B i i := .refl _
      simp [r,d]

/-- Separate two pairs simultaneously, allowing coincidences between sides. -/
theorem twoSides (i j k l : I) :
    (∃ s, legal A B s ∧ s i ≠ s j ∧ s k ≠ s l) ↔
      ¬ together A B i j ∧ ¬ together A B k l := by
  rw [← split, ← split]
  constructor
  · rintro ⟨s,h,d,e⟩
    exact ⟨⟨s,h,d⟩,s,h,e⟩
  · rintro ⟨⟨s,h,d⟩,t,g,e⟩
    by_cases u : s k = s l
    · by_cases v : t i = t j
      · refine ⟨fun x => s x ^^ t x, ?_, ?_, ?_⟩
        · intro z a b ha hb
          simp only [h z a b ha hb,g z a b ha hb]
        · simp only [v]
          cases t j <;> simp [d]
        · simp only [u]
          cases s l <;> simp [e]
      · exact ⟨t,g,v,e⟩
    · exact ⟨s,h,d,u⟩

/-- The unchanged equations, the terminal constraints and the initial
blockage are encapsulated by the displayed assumptions. -/
theorem crossed (R : Prop) (a b c d : Bool)
    (blocked : ¬ (R ∧ a = b ∧ c = d)) :
    (R ∧ a = d ∧ c = b) ↔ (R ∧ a ≠ b ∧ c ≠ d ∧ a = d ∧ c = b) := by
  grind

/-- Simultaneous choice of preparation bits for a fixed final colouring.
Each restriction belongs to a single component. -/
theorem common (P : I → Z → Bool → Prop) :
    (∃ e : I → Bool, ∀ i z, P i z (e i)) ↔
      ∀ i z w, P i z false ∨ P i w true := by
  constructor
  · rintro ⟨e,h⟩ i z w
    cases a : e i
    · exact Or.inl (a ▸ h i z)
    · exact Or.inr (a ▸ h i w)
  · intro h
    suffices aux : ∀ i, ∃ b, ∀ z, P i z b from
      ⟨fun i => Classical.choose (aux i), fun i => Classical.choose_spec (aux i)⟩
    intro i
    by_cases f : ∀ z, P i z false
    · exact ⟨false,f⟩
    · push Not at f
      obtain ⟨z,g⟩ := f
      exact ⟨true,fun w => (h i z w).resolve_left g⟩

variable {V : Type}

/-- Physical transport of an injectively embedded row. -/
theorem transport {W : Type} (E : W → W → Prop) (f : W ↪ V) (p : Equiv.Perm V) (a b : V) :
    (∃ u v, E u v ∧ (f.trans p.toEmbedding) u = a ∧ (f.trans p.toEmbedding) v = b) ↔
    (∃ u v, E u v ∧ f u = p.symm a ∧ f v = p.symm b) := by
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.eq_symm_apply]

/-- The open cycle is given in the direction y ... b. Insert it immediately
after a. The suffix starts at v. The prefix may be empty. -/
theorem insertCycle (R : V → V → Prop) (U M W : List V) (a y b v : V)
    (left : (U ++ [a]).IsChain R) (right : (v :: W).IsChain R)
    (middle : (y :: (M ++ [b])).IsChain R) (h : R a y) (g : R b v)
    (unique : ((U ++ [a]) ++ (v :: W) ++ (y :: (M ++ [b]))).Nodup)
    (cover : ∀ x, x ∈ (U ++ [a]) ++ (v :: W) ++ (y :: (M ++ [b]))) :
    ∃ L : List V, L.IsChain R ∧ L.Nodup ∧ ∀ x, x ∈ L := by
  let L := (U ++ [a]) ++ (y :: (M ++ [b])) ++ (v :: W)
  have eqv : L.Perm ((U ++ [a]) ++ (v :: W) ++ (y :: (M ++ [b]))) := by
    unfold L
    rw [List.append_assoc (U ++ [a]), List.append_assoc (U ++ [a]) (v :: W)]
    exact List.Perm.append_left _ List.perm_append_comm
  refine ⟨L, ?_, eqv.nodup_iff.mpr unique, fun x => eqv.mem_iff.mpr (cover x)⟩
  unfold L
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [List.isChain_append_cons_cons,List.isChain_cons_append_cons_cons]
  exact ⟨left,h,middle,g,right⟩

/-- Endpoint case, in particular the switch of the single edge of T₂.
The new bridge is xy. -/
theorem edgeBridge (R : V → V → Prop) (U W : List V) (x y : V)
    (left : (U ++ [x]).IsChain R) (right : (y :: W).IsChain R) (h : R x y)
    (unique : (U ++ x :: y :: W).Nodup) (cover : ∀ z, z ∈ U ++ x :: y :: W) :
    ∃ L : List V, L.IsChain R ∧ L.Nodup ∧ ∀ z, z ∈ L :=
  ⟨_, List.isChain_append_cons_cons.mpr ⟨left,h,right⟩, unique, cover⟩

/-- Exact change in a one-edge row when a path endpoint trades places
with a cycle neighbour of y. -/
theorem edgeMove [DecidableEq V] (x b y : V) (h : y ≠ x) (g : y ≠ b) :
    (Equiv.swap x b x, Equiv.swap x b y) = (b,y) := by
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h g]

/-- Two defects per path profile. Connectedness is a separate issue. -/
theorem profile [Fintype V] (d : V → ℕ) (lo : ∀ x, 1 ≤ d x) (hi : ∀ x, d x ≤ 2)
    (total : (∑ x, d x) + 2 = 2 * Fintype.card V) :
    (Finset.univ.filter fun x => d x = 1).card = 2 := by
  have e : (∑ x, d x) + (Finset.univ.filter fun x => d x = 1).card =
      2 * Fintype.card V := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _x : V, (2 : ℕ) := Finset.sum_congr rfl fun x _ => by
        have := lo x
        have := hi x
        split <;> omega
      _ = _ := by simp [Nat.mul_comm]
  omega

end E743.Fusion
