import Mathlib.Data.Set.Function
import Mathlib.Logic.Embedding.Basic

namespace SumnerLowDegree.MixedBlock

variable {C I V : Type} {U : I → Type}

/-- The core and its pendant components. Each component has a single
attachment edge, which can take either orientation. -/
inductive AttachArc (core : C → C → Prop) (piece : ∀ i, U i → U i → Prop)
    (parent : I → C) (root : ∀ i, U i) (outgoing : I → Prop) :
    C ⊕ (Σ i, U i) → C ⊕ (Σ i, U i) → Prop where
  | central {x y} : core x y → AttachArc core piece parent root outgoing (.inl x) (.inl y)
  | internal {i} {x y : U i} : piece i x y →
      AttachArc core piece parent root outgoing (.inr ⟨i, x⟩) (.inr ⟨i, y⟩)
  | outward {i} : outgoing i →
      AttachArc core piece parent root outgoing (.inl (parent i)) (.inr ⟨i, root i⟩)
  | inward {i} : ¬ outgoing i →
      AttachArc core piece parent root outgoing (.inr ⟨i, root i⟩) (.inl (parent i))

/-- Local copies from disjoint blocks can be joined to the central copy.
Uniform adjacency to the attachment parent frees the choice of the root image. -/
theorem pack_components {core : C → C → Prop} {piece : ∀ i, U i → U i → Prop}
    {parent : I → C} {root : ∀ i, U i} {outgoing : I → Prop} {R : V → V → Prop}
    (f : C ↪ V) (g : ∀ i, U i ↪ V) (sites : I → Set V)
    (fixed : ∀ {x y}, core x y → R (f x) (f y))
    (localArc : ∀ i {x y}, piece i x y → R (g i x) (g i y))
    (within : ∀ i x, g i x ∈ sites i)
    (offCore : ∀ i x, f x ∉ sites i)
    (apart : ∀ {i j}, i ≠ j → Disjoint (sites i) (sites j))
    (link : ∀ i v, v ∈ sites i →
      (outgoing i → R (f (parent i)) v) ∧ (¬ outgoing i → R v (f (parent i)))) :
    ∃ h : C ⊕ (Σ i, U i) ↪ V,
      ∀ {x y}, AttachArc core piece parent root outgoing x y → R (h x) (h y) := by
  let h : C ⊕ (Σ i, U i) → V := Sum.elim f (fun v => g v.1 v.2)
  have hi : Function.Injective h := by
    intro a b eq
    rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩
    · exact congrArg Sum.inl (f.injective eq)
    · change f a = g j b at eq
      exact (offCore j a (eq.symm ▸ within j b)).elim
    · change g i a = f b at eq
      exact (offCore i b (eq ▸ within i a)).elim
    · change g i a = g j b at eq
      by_cases e : i = j
      · subst j
        exact congrArg (fun x : U i => (Sum.inr ⟨i, x⟩ : C ⊕ (Σ j, U j))) ((g i).injective eq)
      · exact (Set.disjoint_left.mp (apart e) (within i a) (eq.symm ▸ within j b)).elim
  refine ⟨⟨h, hi⟩, ?_⟩
  intro x y arc
  cases arc with
  | central arc => exact fixed arc
  | internal arc => exact localArc _ arc
  | outward edge => exact (link _ _ (within _ _)).1 edge
  | inward edge => exact (link _ _ (within _ _)).2 edge

#print axioms pack_components
end SumnerLowDegree.MixedBlock
