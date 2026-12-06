import Sumner_Check104
namespace SumnerLocal.Round106
open Finset
def pal (x y : Fin 7) := SumnerLocal.Round104.Census.adjacent x.val y.val = true
instance (x y : Fin 7) : Decidable (pal x y) := inferInstanceAs (Decidable (_ = true))
def palettes5 : List (Fin 5 → Fin 7) := [(fun j => ([2,3,4,5,6] : List (Fin 7)).get! j.val),
  (fun j => ([3,4,5,6,2] : List (Fin 7)).get! j.val),
  (fun j => ([4,6,3,2,5] : List (Fin 7)).get! j.val),
  (fun j => ([3,5,6,2,4] : List (Fin 7)).get! j.val),
  (fun j => ([6,2,4,3,5] : List (Fin 7)).get! j.val),
  (fun j => ([3,5,2,4,6] : List (Fin 7)).get! j.val),
  (fun j => ([4,3,5,6,2] : List (Fin 7)).get! j.val),
  (fun j => ([2,4,3,5,6] : List (Fin 7)).get! j.val),
  (fun j => ([3,2,6,4,5] : List (Fin 7)).get! j.val),
  (fun j => ([3,6,2,5,4] : List (Fin 7)).get! j.val),
  (fun j => ([3,4,2,6,5] : List (Fin 7)).get! j.val),
  (fun j => ([2,3,6,4,5] : List (Fin 7)).get! j.val),
  (fun j => ([4,2,3,6,5] : List (Fin 7)).get! j.val),
  (fun j => ([6,3,4,5,2] : List (Fin 7)).get! j.val),
  (fun j => ([2,3,6,5,4] : List (Fin 7)).get! j.val),
  (fun j => ([3,2,6,5,4] : List (Fin 7)).get! j.val),
  (fun j => ([3,4,5,2,6] : List (Fin 7)).get! j.val),
  (fun j => ([3,6,4,2,5] : List (Fin 7)).get! j.val),
  (fun j => ([3,6,5,4,2] : List (Fin 7)).get! j.val),
  (fun j => ([4,3,2,6,5] : List (Fin 7)).get! j.val),
  (fun j => ([2,3,5,4,6] : List (Fin 7)).get! j.val),
  (fun j => ([2,4,6,3,5] : List (Fin 7)).get! j.val),
  (fun j => ([2,6,3,5,4] : List (Fin 7)).get! j.val),
  (fun j => ([2,6,4,3,5] : List (Fin 7)).get! j.val),
  (fun j => ([3,2,4,5,6] : List (Fin 7)).get! j.val),
  (fun j => ([3,5,2,6,4] : List (Fin 7)).get! j.val),
  (fun j => ([6,2,3,4,5] : List (Fin 7)).get! j.val),
  (fun j => ([6,2,3,5,4] : List (Fin 7)).get! j.val),
  (fun j => ([6,3,2,4,5] : List (Fin 7)).get! j.val),
  (fun j => ([6,3,5,2,4] : List (Fin 7)).get! j.val),
  (fun j => ([3,4,2,5,6] : List (Fin 7)).get! j.val),
  (fun j => ([3,4,6,2,5] : List (Fin 7)).get! j.val),
  (fun j => ([3,4,6,5,2] : List (Fin 7)).get! j.val),
  (fun j => ([3,5,4,2,6] : List (Fin 7)).get! j.val),
  (fun j => ([3,5,4,6,2] : List (Fin 7)).get! j.val),
  (fun j => ([3,5,6,4,2] : List (Fin 7)).get! j.val),
  (fun j => ([4,2,3,5,6] : List (Fin 7)).get! j.val),
  (fun j => ([4,3,2,5,6] : List (Fin 7)).get! j.val),
  (fun j => ([4,3,5,2,6] : List (Fin 7)).get! j.val),
  (fun j => ([4,3,6,5,2] : List (Fin 7)).get! j.val)]
def palettes6 : List (Fin 6 → Fin 7) := [(fun j => ([1,2,3,4,5,6] : List (Fin 7)).get! j.val),
  (fun j => ([3,5,1,6,2,4] : List (Fin 7)).get! j.val),
  (fun j => ([1,2,3,5,4,6] : List (Fin 7)).get! j.val),
  (fun j => ([1,2,3,5,6,4] : List (Fin 7)).get! j.val),
  (fun j => ([1,2,4,3,5,6] : List (Fin 7)).get! j.val),
  (fun j => ([3,5,1,2,4,6] : List (Fin 7)).get! j.val),
  (fun j => ([1,3,5,2,6,4] : List (Fin 7)).get! j.val)]
def safe (k : Nat) {n : Nat} (f : Fin n → Fin 7) : Bool :=
  decide (∀ i, k ≤ (f i).val) && decide (∀ i j, f i = f j → i = j)
set_option maxRecDepth 150000
set_option maxHeartbeats 300000000
theorem safe5 : palettes5.all (safe 2) = true := by decide
theorem safe6 : palettes6.all (safe 1) = true := by decide
def cover5 (A B : Finset (Fin 5)) (f : Fin 5 → Fin 7) : Bool :=
  decide (∀ i ∈ A, pal 0 (f i)) && decide (∀ i ∈ B, pal 1 (f i))
def cover6 (A : Finset (Fin 6)) (f : Fin 6 → Fin 7) : Bool :=
  decide (∀ i ∈ A, pal 0 (f i))
theorem lookup5 : ∀ A B : Finset (Fin 5), A.card ≤ 2 → B.card ≤ 2 →
    (A ∩ B).card ≤ 1 → palettes5.any (cover5 A B) = true := by decide
theorem lookup6 : ∀ A : Finset (Fin 6), A.card ≤ 2 →
    palettes6.any (cover6 A) = true := by decide
set_option linter.hashCommand false
#print axioms safe5
#print axioms safe6
#print axioms lookup5
#print axioms lookup6
end SumnerLocal.Round106
