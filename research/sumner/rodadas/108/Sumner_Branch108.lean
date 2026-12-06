import Sumner_TwoLeafPools
namespace SumnerLocal.Round108
open Finset
/-- At a leaf the chosen reserve already satisfies the quota using only
arcs present in the current partial relation. -/
def Good {V : Type*} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]
    (S P Z : Finset V) (j : Nat) :=
  Z ⊆ S ∧ Z.card=2*j ∧ j ≤ (Z∩P).card ∧ ∀ x ∈ S, x ∉ Z → j ≤ (Z.filter (E x)).card

theorem finish {V : Type*} [DecidableEq V] (E G : V → V → Prop) [DecidableRel E] [DecidableRel G]
    (S P Z : Finset V) (j : Nat) (h : Good E S P Z j)
    (incl : ∀ x y, E x y → G x y) (zero : ∀ x ∉ S, ∀ y ∈ P, G x y) :
    Z.card=2*j ∧ ∀ x ∉ Z, j ≤ (Z.filter (G x)).card := by
  refine ⟨h.2.1,?_⟩
  intro x hx
  by_cases inside : x ∈ S
  · apply (h.2.2.2 x inside hx).trans (card_le_card ?_)
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1, incl _ _ (mem_filter.mp hy).2⟩
  · apply h.2.2.1.trans (card_le_card ?_)
    intro y hy
    exact mem_filter.mpr ⟨(mem_inter.mp hy).1,zero _ inside _ (mem_inter.mp hy).2⟩

inductive CoverTree (I R : Type*) where
  | leaf (reserve : R)
  | split (pair : I) (yes no : CoverTree I R)

def Valid {I R : Type*} (win : (I → Bool) → R → Prop) :
    CoverTree I R → ((I → Bool) → Prop) → Prop
  | .leaf r, p => ∀ o, p o → win o r
  | .split i l r, p => Valid win l (fun o => p o ∧ o i=true) ∧
    Valid win r (fun o => p o ∧ o i=false)

theorem cover_sound {I R : Type*} (win : (I → Bool) → R → Prop)
    (tree : CoverTree I R) (agrees : (I → Bool) → Prop)
    (cert : Valid win tree agrees) : ∀ o, agrees o → ∃ r, win o r := by
  induction tree generalizing agrees with
  | leaf r => exact fun o h => ⟨r,cert o h⟩
  | split i l r il ir =>
    intro o h
    cases e : o i with
    | false => exact ir _ cert.2 o ⟨h,e⟩
    | true => exact il _ cert.1 o ⟨h,e⟩
set_option linter.hashCommand false
#print axioms finish
#print axioms cover_sound
end SumnerLocal.Round108
